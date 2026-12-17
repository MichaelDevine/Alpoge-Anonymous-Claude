import Proofs.Matrix.MatrixDetTraceInjective
import Proofs.MvPolynomial.MvpolyMatrixFinrank10
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly15
import Proofs.MvPolynomial.MvpolyPolyFinsetLe2
import Proofs.General.AuxLeLemmas198
import Proofs.Matrix.MatrixTraceSubmoduleLe5
import Proofs.Matrix.MatrixSubmoduleLinearMapEq24

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.W.AuxStruct4
open Matrix aux_sym_6671 aux_sym_6671.L aux_sym_6671.aux_sym_6529.aux_sym_5268 AuxNs924 Submodule
open aux_sym_6671.W (auxDef_2239 auxDef_194 aux_sym_8415 matrixDef_334)

variable {R N k l : ℕ} {a b c : Type} {M M' : Matrix a b ℚ} {q : ℚ}
theorem aux_sym_333 (i k R : ℕ) : aux_sym_9569^[k + i] R = aux_sym_9569^[i] (aux_sym_9569^[k] R) := by rw [add_comm, Function.iterate_add_apply]
theorem aux_lem_9534 (h : aux_sym_1701 N q) : aux_sym_1701 N (q : ℂ) := h.imp fun P k => ⟨k.1, k.2.1, k.2.2.1,
  (Polynomial.aeval_algHom_apply (Rat.castHom ℂ).toIntAlgHom q P).trans (by rw [k.2.2.2, map_zero])⟩
def Q (R k : ℕ) (M : Matrix a b ℚ) : Prop := AuxNs4330 (aux_sym_9569^[k] R) M
theorem Q.mono (h : Q R k M) (e : k ≤ l := by omega) : Q R l M := fun i j => aux_sym_8505 (h i j) (aux_lem_25700 e R)
theorem Q.aux_sym_79 (h : Q R k M) : Q R k Mᵀ := fun i j => h j i
section
variable (aux_sym_1298 : K.ringHomComplexNormDef)
include aux_sym_1298
theorem aux_sym_145 (h : aux_sym_1701 N q) : ⌈q⌉₊ ≤ N := Nat.ceil_le.2 (by
  have : (q.num : ℚ) ≤ N := by exact_mod_cast (le_abs_self _).trans ((aux_sym_1298 N _ (aux_lem_9534 h)).2.2.2.2.2.2 q rfl).2
  rw [← q.num_div_den, div_le_iff₀ (Nat.cast_pos.2 q.den_pos)]
  exact this.trans (le_mul_of_one_le_right N.cast_nonneg (Nat.one_le_cast.2 q.den_pos)))
theorem den {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℚ} (h : AuxNs4330 N M) : matrixDef_334 N.factorial M :=
  ⟨_, N.factorial_pos, le_rfl, fun i j => Nat.dvd_factorial (M i j).den_pos ((aux_sym_1298 N _ (aux_lem_9534 (h i j))).2.2.2.2.2.2 _ rfl).1⟩
end
variable (g : aux_sym_6058 R)
include g
theorem aux_sym_105 (k : ℕ) : 2 ≤ aux_sym_9569^[k] R := le_trans (le_trans (by norm_num) g) (aux_sym_2349 k R)
theorem aux_sym_178 {z : ℤ} (h : |z| ≤ 1) : aux_sym_1701 (aux_sym_9569^[k] R) (z : ℚ) := have := aux_sym_105 g k; aux_lem_17504 (by omega) (by omega)
theorem Q.aux_sym_249 (h : Q R k M) (e : k ≤ 16384 := by omega) : AuxNs4330 (A 1 R) M := fun i j => aux_sym_8505 (h i j) (aux_le_lem_5047 g e)
theorem Q.add (h : Q R k M) (h' : Q R k M') : Q R (k + 4) (M + M') := fun i j => aux_sym_333 4 k R ▸ aux_lem_16060 (h i j) (h' i j) (aux_sym_105 g k)
theorem Q.smul (p : aux_sym_1701 (aux_sym_9569^[k] R) q) (h : Q R k M) : Q R (k + 4) (q • M) := fun i j => aux_sym_333 4 k R ▸ aux_lem_24486 p (h i j) (aux_sym_105 g k)
theorem Q.aux_sym_62 [DecidableEq a] (z : ℤ) (h : |z| ≤ 1) : Q R k (z • 1 : Matrix a a ℚ) := fun i j => by
  rw [Matrix.smul_apply, one_apply]
  split_ifs
  exacts [by simpa using aux_sym_178 g h, by simpa using aux_sym_178 g (z := 0) (by simp)]
theorem aux_sym_10448 [Fintype b] (n : Fintype.card b ≤ R) {u v : b → ℚ} (p : ∀ i, aux_sym_1701 (aux_sym_9569^[k] R) (u i)) (r : ∀ i, aux_sym_1701 (aux_sym_9569^[k] R) (v i)) :
    aux_sym_1701 (aux_sym_9569^[k + 8] R) (∑ i, u i * v i) :=
  aux_sym_333 4 (k + 4) R ▸ sum_mem_of_card_lem_2 (n.trans (aux_sym_2349 _ R)) fun i _ => aux_sym_333 4 k R ▸ aux_lem_24486 (p i) (r i) (aux_sym_105 g k)
theorem Q.mul [Fintype b] (n : Fintype.card b ≤ R) {C : Matrix b c ℚ} (h : Q R k M) (h' : Q R k C) : Q R (k + 8) (M * C) :=
  fun i j => aux_sym_10448 g n (h i) (h' · j)
section
variable [Fintype a] [DecidableEq a] (n : Fintype.card a ≤ R) {M : Matrix a a ℚ} (h : Q R k M)
include n h
theorem Q.det : aux_sym_1701 (aux_sym_9569^[k + 12] R) M.det := by
  rw [det_apply', aux_sym_333 4 (k + 8)]
  refine sum_mem_of_card_lem_2 ?_ fun σ _ => ?_
  · rw [Finset.card_univ, Fintype.card_perm]
    exact (Nat.factorial_le (n.trans (Nat.le_add_right R 2))).trans ((Nat.factorial_le_pow _).trans (aux_lem_25700 (by omega : 1 ≤ k + 8) R))
  · rw [aux_sym_333 4 (k + 4)]
    exact aux_lem_24486 (aux_sym_178 g (by rw [Int.abs_eq_natAbs, Int.units_natAbs]; rfl)) (aux_sym_333 4 k R ▸ prod_lem_103 (n.trans (aux_sym_2349 k R)) fun i _ => h _ i) (aux_sym_105 g _)
theorem Q.aux_decl_130 : Q R (k + 16) M⁻¹ := by
  rw [inv_def, Ring.inverse_eq_inv']
  refine Q.smul g (aux_lem_4805 (h.det g n)) fun x y => adjugate_apply M x y ▸ Q.det g n fun u v => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [by simpa using aux_sym_178 g (z := 1) le_rfl, by simpa using aux_sym_178 g (z := 0) (by simp), h u v]
end
section
variable {n : ℕ} {L : MatrixSumStruct n} (s : aux_sym_270 L R)
include s
theorem aux_lem_13801 (i j l) : aux_sym_1701 (aux_sym_9569^[k] R) (L.c i j l : ℚ) :=
  aux_lem_17504 ((s.2 i j l).trans (Nat.cast_le.2 (aux_sym_2349 k R))) (one_le_two.trans (aux_sym_105 g k))
theorem aux_lem_9626 {v : aux_sym_3583 n ℚ} (h : ∀ i, aux_sym_1701 (aux_sym_9569^[k] R) (v i)) : Q R (k + 8) (ad L ℚ v) := fun x y => by
  simpa [ad, Matrix.sum_apply] using aux_sym_10448 g ((Fintype.card_fin n).trans_le s.1) h fun i => aux_lem_13801 g s i x y
theorem aux_lem_1996 : Q R 12 (aux_sym_9261 L ℚ) := fun i j => by
  have c := (Fintype.card_fin n).trans_le s.1
  have := sum_mem_of_card_lem_2 (s := Finset.univ) (c.trans (aux_sym_2349 _ R)) fun x _ => aux_sym_10448 (k := 0) g c (aux_lem_13801 g s i x) (aux_lem_13801 g s j · x)
  rw [← aux_sym_333] at this
  simpa [aux_sym_9261, trace, mul_apply] using this
end
variable {D H : AuxStruct54} {t : aux_sym_5046 D.n ℚ} {φ ψ} {z : aux_sym_3583 D.n ℝ}
omit g in
theorem option_iff_lem_2 (tt : t * t = 1) {x : aux_sym_3583 D.n ℚ} : aux_sym_8218 x ∈ aux_sym_1100 D t ↔ ∀ i : Option (Fin D.n),
    (i.elim (t + (-1 : ℤ) • 1) fun i => ad D.L ℚ (((1 : ℤ) • 1 + t)ᵀ i)) *ᵥ x = 0 := by
  have o : aux_sym_8218 (0 : aux_sym_3583 D.n ℚ) = 0 := funext fun _ => Rat.cast_zero
  have e : ∀ u : aux_sym_3583 D.n ℝ, aux_sym_4062 (1 + t) *ᵥ u = ∑ i, u i • aux_sym_8218 ((1 + t)ᵀ i) := fun u => funext fun j => by
    simp [mulVec, dotProduct, aux_sym_4062, aux_sym_8218, mul_comm, -transpose_add]
  rw [Option.forall, one_smul, neg_one_zsmul]
  refine and_congr (by rw [eq_of_matrix_lem_481, aux_lem_8427.eq_iff, Option.elim, add_mulVec, neg_mulVec, one_mulVec, add_neg_eq_zero])
    ⟨fun h i => aux_lem_8427 ((aux_eq_lem_7051 _ _).symm.trans ((h _ ?_).trans o.symm)), fun h u p => ?_⟩
  · simpa [e, Pi.single_apply, -transpose_add] using aux_sym_4550 tt (Pi.single i 1)
  · have : ad D.L ℝ (aux_sym_4062 (1 + t) *ᵥ u) *ᵥ aux_sym_8218 x = 0 := by
      rw [e, sum_eq_of_finset_lem_161, sum_mulVec]
      exact Finset.sum_eq_zero fun i _ => by
        rw [aux_sym_8511, smul_mulVec]; exact smul_eq_zero_of_right _ ((aux_eq_lem_7051 _ _).trans ((congrArg aux_sym_8218 (h i)).trans o))
    rwa [eq_of_matrix_lem_295, aux_eq_lem_4667, add_mulVec, one_mulVec, p, ← two_smul ℝ u, aux_sym_8511, smul_mulVec, smul_eq_zero_iff_right two_ne_zero] at this
theorem aux_sym_9445 (aux_sym_1298 : K.ringHomComplexNormDef) (aux_sym_7392 : K.auxDef_961) (tt : t * t = 1) (s : aux_sym_270 D.L R) (h : AuxNs4330 R t) (W : ℕ) : span ℝ (aux_sym_4529 D t W) ≤ span ℝ (aux_sym_4529 D t (A 7 R)) := by
  have h0 : Q R 0 t := h
  obtain ⟨M, m1, aux_sym_1112⟩ : ∃ M : Option (Fin D.n) → aux_sym_5046 D.n ℚ, (∀ i, AuxNs4330 (A 1 R) (M i)) ∧ ∀ x, aux_sym_8218 x ∈ aux_sym_1100 D t ↔ ∀ i, M i *ᵥ x = 0 :=
    ⟨_, Option.forall.2 ⟨(h0.add g (Q.aux_sym_62 g _ le_rfl)).aux_sym_249 g, fun i => (aux_lem_9626 g s (((Q.aux_sym_62 g _ le_rfl).add g h0).aux_sym_79 i)).aux_sym_249 g⟩, fun _ => option_iff_lem_2 tt⟩
  have u : ∀ x : aux_sym_3583 D.n ℚ, (∀ l ∈ Set.range fun (p : _ × _) j => (M p.1 p.2 j : ℂ), l ⬝ᵥ (fun i => (x i : ℂ)) = 0) ↔ aux_sym_8218 x ∈ aux_sym_1100 D t := fun x => by
    simp only [aux_sym_1112, Set.forall_mem_range, Prod.forall, funext_iff, mulVec, dotProduct, Pi.zero_apply, ← Rat.cast_mul, ← Rat.cast_sum,
      Rat.cast_eq_zero]
  refine span_le.2 ?_
  rintro _ ⟨⟨v, rfl⟩, p, -⟩
  have := (aux_sym_7392 _ (A 1 R) _ (AuxNs4961.aux_sym_7269 g) (AuxNs4961.aux_sym_151 ((Fintype.card_fin _).trans_le s.1)) (Set.forall_mem_range.2 fun p j => aux_lem_9534 (m1 p.1 p.2 j.1))).1
    (aux_sym_7755 v) ((u _).2 p) fun i => Rat.den_intCast _
  refine (AddSubgroup.closure_le ((span ℝ (aux_sym_4529 D t (A 7 R))).toAddSubgroup.comap ((Rat.castHom ℝ).toAddMonoidHom.compLeft _))).2
    ?_ this
  rintro x ⟨x1, aux_sym_9368⟩
  refine subset_span ⟨⟨fun i => (x i).num, funext fun i => congrArg Rat.cast (Rat.coe_int_num_of_den_eq_one (aux_sym_9368 i).1)⟩, (u x).1 x1, ?_⟩
  have a : ∀ i, |aux_sym_8218 x i| ≤ A 2 R := fun i => show |(x i : ℝ)| ≤ _ by exact_mod_cast (aux_sym_9368 i).2
  have b : ∀ i j, |aux_sym_9261 D.L ℝ i j| ≤ (A 1 R + 1 : ℕ) := fun i j => by
    have := (aux_sym_1298 _ _ (aux_lem_9534 ((aux_lem_1996 g s).aux_sym_249 g (by omega) i j))).1
    rw [Complex.norm_ratCast, ← Nat.cast_succ] at this
    rwa [← aux_eq_lem_3976]
  refine (neg_le_abs _).trans ((B.AuxNs3076.aux_sym_6682 s.1 a fun i => B.AuxNs3076.aux_sym_6682 s.1 (b i) a).trans ?_)
  exact_mod_cast AuxNs4961.up (AuxNs4961.aux_sym_255 g (AuxNs4961.aux_sym_151 le_rfl) (AuxNs4961.aux_sym_255 g (AuxNs4961.up le_rfl) (AuxNs4961.aux_sym_255 g (AuxNs4961.aux_sym_151 le_rfl) (AuxNs4961.aux_sym_255 (j := 2) g
    (AuxNs4961.ad g le_rfl (AuxNs4961.aux_sym_2745 g (by decide))) le_rfl))))
theorem aux_decl_34 (aux_sym_1298 : K.ringHomComplexNormDef) (aux_sym_7392 : K.auxDef_961) (Y : aux_sym_10140 D H t φ ψ z q) (tt : t * t = 1) (s : aux_sym_270 D.L R) (s' : aux_sym_270 H.L R) (h : AuxNs4330 R t) (p : AuxNs4330 R φ) :
    (aux_sym_1701 (A 1 R) q ∧ q.num.natAbs ≤ A 1 R ∧ q.den ≤ A 1 R ∧ ⌈q⌉₊ ≤ A 1 R ∧ ⌈q⁻¹⌉₊ ≤ A 1 R) ∧ AuxNs4330 (A 1 R) ψ ∧
      (matrixDef_334 (A 2 R) t ∧ matrixDef_334 (A 2 R) φ ∧ matrixDef_334 (A 2 R) (φ * ψ)) ∧ z ∈ span ℝ (aux_sym_4529 D t (A 7 R)) := by
  have p0 : Q R 0 φ := p
  have c := (Fintype.card_fin _).trans_le s.1
  have c' := (Fintype.card_fin _).trans_le s'.1
  have d := det_ne_zero_lem_7 (R := ℚ) H.mem
  have aux_sym_5336 := p0.aux_sym_79.mono.mul g c (aux_lem_1996 g s)
  have aux_sym_5555 := Y.k ▸ aux_sym_5336.mul g c p0.mono
  have e : ψ = (q • aux_sym_9261 H.L ℚ)⁻¹ * (φᵀ * aux_sym_9261 D.L ℚ) := by
    rw [← Y.p, nonsing_inv_mul_cancel_left _ _ (by rw [det_smul]; exact (mul_ne_zero (pow_ne_zero _ Y.q0.ne') d).isUnit)]
  have aux_sym_3657 := e ▸ (aux_sym_5555.aux_decl_130 g c').mul g c' aux_sym_5336.mono
  have aux_sym_9236 := ((aux_sym_5555.mul g c' ((aux_lem_1996 g s').aux_decl_130 g c')).aux_sym_249 g) ⟨0, aux_sym_6529.aux_sym_7990.aux_sym_10535 Y.S.hom.1⟩ ⟨0, aux_sym_6529.aux_sym_7990.aux_sym_10535 Y.S.hom.1⟩
  rw [smul_mul_assoc, mul_nonsing_inv _ d.isUnit, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at aux_sym_9236
  have aux_sym_4183 := (aux_sym_1298 _ _ (aux_lem_9534 aux_sym_9236)).2.2.2.2.2.2 q rfl
  have f := fun {m n} {M : Matrix (Fin m) (Fin n) ℚ} (h : AuxNs4330 (A 1 R) M) => aux_sym_6529.aux_sym_7990.aux_lem_9774 (den aux_sym_1298 h) (AuxNs4961.aux_sym_3081 g le_rfl)
  exact ⟨⟨aux_sym_9236, by have := aux_sym_4183.2; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this, aux_sym_4183.1, aux_sym_145 aux_sym_1298 aux_sym_9236, aux_sym_145 aux_sym_1298 (aux_lem_4805 aux_sym_9236)⟩, aux_sym_3657.aux_sym_249 g,
    ⟨f (Q.aux_sym_249 (k := 0) g h), f (p0.aux_sym_249 g), f ((p0.mono.mul g c' aux_sym_3657).aux_sym_249 g)⟩, Y.aux_sym_9445.elim fun W => (aux_sym_9445 g aux_sym_1298 aux_sym_7392 tt s h W ·)⟩
theorem aux_lem_20896 (s₀ : auxDef_194 D) (s : aux_sym_270 D.L R) (c : ∀ ω ∈ auxDef_2239 D, ω * t = t * ω) (d : matrixDef_334 (A 2 R) t) : ∃ c ≤ A 12 R, ∀ D' ι N X, aux_sym_8415 D D' ι N X →
    ∃ t', t' * ι = ι * t ∧ (∀ ω ∈ auxDef_2239 D', ω * t' = t' * ω) ∧ matrixDef_334 ((N + 2) ^ c) t' :=
  (W.ext s₀ c s.2 d).imp fun _ h => ⟨h.1.trans (by
    have := s.1
    have := le_refl R
    have := le_refl (A 2 R)
    unfold aux_sym_9191
    repeat' first | exact AuxNs4961.aux_sym_151 ‹_› | exact AuxNs4961.up ‹_› | exact AuxNs4961.aux_sym_2745 g (by decide) | with_reducible first | apply AuxNs4961.ad g | apply AuxNs4961.aux_sym_255 g | apply AuxNs4961.aux_sym_9569 g | apply AuxNs4961.aux_sym_3081 g), h.2⟩

end aux_sym_4729.W.AuxStruct4
