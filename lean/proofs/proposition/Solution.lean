import Target
import Mathlib

open Finset SimpleGraph

private theorem removableMatchingFromTree {n : ℕ} (G T : SimpleGraph (Fin n))
    (hG : graphCubic G) (hT : T.IsTree) (hTG : T ≤ G) :
    ∃ M : Finset (Sym2 (Fin n)), graphRemovable G 1 M ∧
      Disjoint M (graphTreeEdges T) ∧
      M.card = n / 2 + 1 - graphLeafCount T := by
  classical
  let edges := G.edgeSet.toFinset
  let tree := T.edgeSet.toFinset
  let offTree := edges \ tree
  let leaves := Finset.univ.filter (fun v => (T.neighborSet v).ncard = 1)
  have hsub : tree ⊆ edges := by
    intro e he
    exact Set.mem_toFinset.mpr (edgeSet_mono hTG (Set.mem_toFinset.mp he))
  have htreeCard : tree.card + 1 = n := by
    simpa [tree, edgeFinset] using hT.card_edgeFinset
  have hdegrees : ∀ v, G.degree v = 3 := fun v => by simpa using hG v
  obtain ⟨v0⟩ := hT.connected.nonempty
  have hn : 3 < n := by
    simpa [hdegrees] using G.degree_lt_card_verts v0
  have hGcard : 2 * edges.card = 3 * n := by
    simpa [edges, edgeFinset, hdegrees, mul_comm] using G.sum_degrees_eq_twice_card_edges.symm
  have hTdeg (v : Fin n) : 0 < T.degree v := by
    let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨w, hw⟩ := exists_ne v
    exact (hT.connected v w).degree_pos_left hw.symm
  have hincCard (A : SimpleGraph (Fin n)) (v : Fin n) :
      ((A.edgeSet.toFinset).filter (v ∈ ·)).card = A.degree v := by
    simpa only [edgeFinset, A.incidenceFinset_eq_filter] using A.card_incidenceFinset_eq_degree v
  have hoffCard (v : Fin n) :
      (offTree.filter (v ∈ ·)).card + T.degree v = 3 := by
    have hs : tree.filter (v ∈ ·) ⊆ edges.filter (v ∈ ·) := filter_subset_filter _ hsub
    have h := card_sdiff_add_card_eq_card hs
    have he : edges.filter (v ∈ ·) \ tree.filter (v ∈ ·) = offTree.filter (v ∈ ·) := by
      ext e
      simp only [offTree, mem_filter, mem_sdiff]
      tauto
    rw [he, hincCard T, hincCard G, hdegrees] at h
    exact h
  have htwo (v : Fin n) : (offTree.filter (v ∈ ·)).card ≤ 2 := by
    have := hoffCard v
    have := hTdeg v
    omega
  have hleaf (v : Fin n) (hv : v ∈ leaves) : ∃ e ∈ offTree, v ∈ e := by
    have hd : T.degree v = 1 := by simpa [leaves] using hv
    have h := hoffCard v
    obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < (offTree.filter (v ∈ ·)).card)
    exact ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2⟩
  choose selected hselected hins using hleaf
  let drop := leaves.attach.image (fun v => selected v.val v.property)
  let available := offTree \ drop
  have hdrop : drop ⊆ offTree := by
    intro e he
    obtain ⟨v, -, rfl⟩ := mem_image.mp he
    exact hselected v.val v.property
  have hdropCard : drop.card ≤ leaves.card := by
    simpa [drop] using (card_image_le (s := leaves.attach)
      (f := fun v => selected v.val v.property))
  have havailableDegree (v : Fin n) : (available.filter (v ∈ ·)).card ≤ 1 := by
    have hs : available.filter (v ∈ ·) ⊆ offTree.filter (v ∈ ·) :=
      filter_subset_filter _ sdiff_subset
    by_cases hv : v ∈ leaves
    · have he : selected v hv ∈ offTree.filter (v ∈ ·) :=
        mem_filter.mpr ⟨hselected v hv, hins v hv⟩
      have he' : selected v hv ∉ available.filter (v ∈ ·) := by
        intro hin
        exact (mem_sdiff.mp (mem_filter.mp hin).1).2 (mem_image.mpr ⟨⟨v, hv⟩, by simp, rfl⟩)
      have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs, fun h => he' (h ▸ he)⟩)
      have := htwo v
      omega
    · have hd : T.degree v ≠ 1 := by simpa [leaves] using hv
      have hb := hTdeg v
      have hsum := hoffCard v
      have hcard := card_le_card hs
      omega
  have hk : n / 2 + 1 - leaves.card ≤ available.card := by
    have h₁ := card_sdiff_add_card_eq_card hsub
    have h₂ := card_sdiff_add_card_eq_card hdrop
    change available.card + drop.card = offTree.card at h₂
    change offTree.card + tree.card = edges.card at h₁
    omega
  obtain ⟨M, hM, hMcard⟩ := exists_subset_card_eq hk
  have hMoff : M ⊆ offTree := hM.trans sdiff_subset
  have hMtree : Disjoint M tree := disjoint_left.mpr fun e he ht => (mem_sdiff.mp (hMoff he)).2 ht
  refine ⟨M, ⟨⟨?_, ?_⟩, ?_⟩, hMtree, hMcard⟩
  · intro e he
    exact Set.mem_toFinset.mp (mem_sdiff.mp (hMoff he)).1
  · intro e he f hf v hev hfv
    exact card_le_one.mp (havailableDegree v)
      e (mem_filter.mpr ⟨hM he, hev⟩) f (mem_filter.mpr ⟨hM hf, hfv⟩)
  · have hconnected : (G.deleteEdges (M : Set _)).Connected := by
      refine hT.connected.mono (fun u v ht => deleteEdges_adj.mpr ⟨hTG ht, ?_⟩)
      exact fun hm => disjoint_left.mp hMtree hm (Set.mem_toFinset.mpr (T.mem_edgeSet.mpr ht))
    refine ⟨by omega, fun S hs => ?_⟩
    have he : S = ∅ := card_eq_zero.mp (by omega)
    subst S
    have hu : (((∅ : Finset (Fin n)) : Set (Fin n))ᶜ) = Set.univ := by simp
    rw [hu]
    exact (G.deleteEdges (M : Set _)).induceUnivIso.connected_iff.mpr hconnected

theorem wishpool_solution : wishpool_target_prop := by
  intro n G T cubic tree subgraph
  exact removableMatchingFromTree G T cubic tree subgraph
