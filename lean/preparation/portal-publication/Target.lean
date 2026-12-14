import Mathlib

open SimpleGraph

def graphCubic {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ v : Fin n, (G.neighborSet v).ncard = 3

def graphMatching {n : ℕ} (G : SimpleGraph (Fin n))
    (M : Finset (Sym2 (Fin n))) : Prop :=
  (M : Set (Sym2 (Fin n))) ⊆ G.edgeSet ∧
    ∀ e ∈ M, ∀ f ∈ M, ∀ v : Fin n, v ∈ e → v ∈ f → e = f

def graphKConnected {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  k < n ∧ ∀ S : Finset (Fin n), S.card < k →
    (G.induce ((S : Set (Fin n))ᶜ)).Connected

def graphRemovable {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    (M : Finset (Sym2 (Fin n))) : Prop :=
  graphMatching G M ∧ graphKConnected (G.deleteEdges (M : Set (Sym2 (Fin n)))) k

noncomputable def graphTreeEdges {n : ℕ} (T : SimpleGraph (Fin n)) :
    Finset (Sym2 (Fin n)) := by
  classical
  exact T.edgeFinset

noncomputable def graphLeafCount {n : ℕ} (T : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact (Finset.univ.filter (fun v => (T.neighborSet v).ncard = 1)).card

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (G T : SimpleGraph (Fin n)), graphCubic G → T.IsTree → T ≤ G →
    ∃ M : Finset (Sym2 (Fin n)), graphRemovable G 1 M ∧
      Disjoint M (graphTreeEdges T) ∧ M.card = n / 2 + 1 - graphLeafCount T

