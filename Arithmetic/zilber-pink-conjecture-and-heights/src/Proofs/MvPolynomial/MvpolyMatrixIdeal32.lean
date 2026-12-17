import Proofs.Galois.GaloisIntermediateFieldMvpoly2
import Proofs.Derivation.DerivationMvpolyPoly74
import Proofs.MvPolynomial.MvpolyComplexCardExists
import Proofs.General.AuxLemmas1636

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_7103.aux_sym_6279
open Matrix MvPolynomial aux_sym_6671 AuxNs4961 aux_sym_4729.K
variable {ι : Type} [Fintype ι] {f : MvPolynomial ι ℂ} {Z : (ι → ℂ) → Prop}

theorem gen {R : ℕ} (aux_sym_8675 : aux_sym_6058 R) (n : Fintype.card ι ≤ R) (h : aux_sym_7604 R Z) (J : Ideal (MvPolynomial ι ℂ))
    (k : ∀ f, AuxNs30 (A 10 R) f → (∀ p, Z p → eval p f = 0) → f ∈ J) (z : ∀ p, Z p → eval p f = 0) : f ∈ J := by
  have : aux_sym_2733 (aux_sym_4813 aux_sym_8675) (Fintype.card ι) 0 := ⟨n⟩
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_4813 aux_sym_8675) h).comp
  have := ((AuxNs366.aux_sym_407 Unit ι (A 1 R) (fun p => Z p.2) () (aux_sym_7269 aux_sym_8675) (aux_le_lem_3231 aux_sym_8675 _) (aux_sym_151 n) (aux_lem_3209 aux_sym_8675)).2 _ (Set.mem_insert _ _)).2 nofun
  rw [aux_eq_lem_6854] at this
  exact (this.le.trans (Ideal.span_le.2 fun f m => k f m.2 m.1)) z

theorem rel : auxDef_3761 := fun κ τ _ _ Z u R aux_sym_8675 n h c ⟨P, p0, p1⟩ => by
  have : aux_sym_2733 (aux_sym_4813 aux_sym_8675) (Fintype.card κ) 0 := ⟨le_of_add_le_left n⟩
  have : aux_sym_2733 (aux_sym_4813 aux_sym_8675) (Fintype.card τ) 0 := ⟨le_of_add_le_right n⟩
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_4813 aux_sym_8675) h).comp
  by_contra k
  refine p0 (gen (Z := fun q => ∃ p, Z p ∧ p ∘ u = q) (aux_sym_7269 aux_sym_8675) (aux_sym_151 (by omega)) (aux_lem_3209 aux_sym_8675) ⊥ (fun f a b => ?_) fun _ ⟨p, z, e⟩ => e ▸ p1 p z)
  rw [Ideal.mem_bot, ← sum_homogeneousComponent f]
  refine Finset.sum_eq_zero fun e m => by_contra fun q => k ⟨e, up ((Nat.le_of_lt_succ (Finset.mem_range.1 m)).trans
    (a.1.trans_eq aux_eq_lem_6854)), _, q, homogeneousComponent_isHomogeneous _ _, fun p z => ?_⟩
  exact aux_sym_158 (fun s n => b _ ⟨_, c p z s n, rfl⟩) e

theorem aux_decl_804 : mvpolyDetComplexDef_7 := fun Ω _ _ N aux_sym_6930 _ ι _ G b Z R j P Q aux_sym_8675 n h c hG d al a0 hP p => by
  classical
  have pj : ∀ {P Q}, aux_sym_9059 aux_sym_6930 G b P Q ↔ eval (fun t => aux_sym_6930.ev (G t)) P = 1 ∧
      ∀ t a, aeval G P * aux_sym_7230 aux_sym_6930 a (G t) = ∑ r, aeval G (Q t r) * aux_sym_7230 aux_sym_6930 a (G (b r)) := fun {P Q} => and_congr
    (Eq.congr_left (DFunLike.congr_fun (comp_aeval G aux_sym_6930.ev) P)) (forall_congr' fun t =>
      ⟨fun h => Fin.cases h.1 h.2, fun h => ⟨h 0, fun a => h a.succ⟩⟩)
  obtain ⟨p0, p1⟩ := pj.1 p
  have B := aux_sym_7269 (j := 10) aux_sym_8675
  obtain ⟨P', Q', u, x0, x1⟩ := aux_sym_4960 (𝓕 := {f : MvPolynomial ι ℂ // AuxNs30 (A 10 R) f ∧ ∀ p, Z p → eval p f = 0}) (φ := fun f t => pderiv t f.1)
    (b := b) (j := j) (aux_sym_7269 (j := 1) B) (aux_sym_151 (aux_sym_151 (by omega))) (aux_sym_151 (aux_sym_151 (by omega))) (aux_sym_151 (aux_sym_151 (by omega))) (aux_sym_4729.K.P.aux_lem_13039 h (aux_sym_151 (aux_sym_151 le_rfl)))
    (fun t => aux_sym_7446 (a0 t) (aux_sym_151 (aux_sym_151 le_rfl))) (fun f t => AuxNs924.aux_sym_2248 (aux_sym_4970.aux_lem_17191 f.2.1 (aux_sym_4729.K.P.aux_sym_105 B) t) (((aux_sym_4813 B).aux_sym_212 0 4).trans (aux_le_lem_1210 B 1)))
    ⟨hP.1.totalDegree_le, fun t r => (hP.2 t r).totalDegree_le⟩ ⟨p0, fun p z => (aux_decl_354 aux_sym_6930 c hG d hP p1 p z).imp_left fun k f => k _ f.2.2⟩
  rw [aux_eq_lem_6854, aux_eq_lem_6854] at u
  exact ⟨P', Q', ⟨AuxNs924.aux_sym_2248 u.1 (aux_le_lem_8047 (by decide)), fun t r => AuxNs924.aux_sym_2248 (u.2 t r) (aux_le_lem_8047 (by decide))⟩, pj.2 ⟨x0, fun t a =>
    aux_decl_257 aux_sym_6930 c hG d (fun J k f => gen aux_sym_8675 (by omega) h J k) (fun p z => (x1 p z).imp_left fun k f u w => k ⟨f, u, w⟩) t a (al t)⟩⟩
end aux_sym_4729.aux_sym_7103.aux_sym_6279
