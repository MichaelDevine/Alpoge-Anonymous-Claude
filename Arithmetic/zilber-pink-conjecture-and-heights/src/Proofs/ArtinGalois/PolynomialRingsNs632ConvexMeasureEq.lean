import Proofs.ArtinGalois.FArtinGalois1410
import Proofs.MatrixLinear.ArtinGaloisNs1886MatrixLinearIff
import Proofs.CoreArithmetic.MatrixLinearNs806MatrixEq2002

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.F.PolynomialRingsNs632
open PureShimura PureShimura.L PureShimura.PolynomialRingsNs280 Matrix Module IntermediateField
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MatrixLinearNs806.ArtinGaloisNs1886 (core_arithmetic_eq_lem_20128)

theorem convex_measure_eq_lem_1212 {D : PolynomialRingsNs280} {P s : matrixLinearDef_768 D.n} {c : ℝ} {y} (a : IsMatrixLinearEqPred634 D.L D.y₀ s) (h : D.PolynomialRingsNs6 P c y) : D.PolynomialRingsNs6 (s * P) c (arithmeticAction s y) := by
  have e : (artinGaloisDef_1108 ℝ s)ᵀ * D.exp_norm_exists_lem_6 (arithmeticAction s y) * artinGaloisDef_1108 ℝ s = D.exp_norm_exists_lem_6 y := by
    have : ad D.L ℝ (arithmeticAction s y) * artinGaloisDef_1108 ℝ s = artinGaloisDef_1108 ℝ s * ad D.L ℝ y := (matrix_linear_eq_lem_11240 a y).symm
    rw [exp_norm_exists_lem_6, exp_norm_exists_lem_6, mul_neg, neg_mul, ← mul_assoc, mul_assoc _ _ (artinGaloisDef_1108 ℝ s), add_mul, smul_mul_assoc, sq, mul_assoc (ad _ _ _), this,
      ← mul_assoc (ad _ _ _), this, mul_assoc (artinGaloisDef_1108 ℝ s), ← mul_smul_comm, one_mul, ← mul_one_add, ← mul_assoc, det_ne_zero_lem_166 a, sq]
  refine ⟨a.2.le ⟨y, h.1, rfl⟩, h.2.imp fun χ k => ?_⟩
  rw [← e] at k
  change MatrixLinearNs2372.ConvexMeasureNs1494 c ((artinGaloisDef_1108 ℝ (s * P))ᵀ * _ * artinGaloisDef_1108 ℝ (s * P)) χ
  rw [matrix_eq_lem_940, transpose_mul]
  simpa only [mul_assoc] using k
open Classical in
theorem artin_galois_prop_lem_402 (lv : PureShimura.F.CanonicalHeights) {D : PolynomialRingsNs280} {M M' : ℕ} {PP T : Finset (matrixLinearDef_768 D.n)} {c : ℝ} (h : IsArtinGaloisExistsPred506 D M' PP c)
    (t : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M', ∃ s ∈ T, s * γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) : IsArtinGaloisExistsPred506 D M (Finset.image₂ (· * ·) T PP) c := fun y m => by
  obtain ⟨γ, a, P, b, r⟩ := h y m
  obtain ⟨s, u, v⟩ := t γ a
  have := mul_mem (MatrixLinearNs806.core_arithmetic_le_lem_6248 (one_dvd _) v) (inv_mem (MatrixLinearNs806.core_arithmetic_le_lem_6248 (one_dvd _) a))
  rw [mul_inv_cancel_right] at this
  exact ⟨_, v, _, Finset.mem_image₂_of_mem u b, WittSubspaceNs26.core_arithmetic_eq_lem_24950 s γ y ▸ convex_measure_eq_lem_1212 (((lv D 1).1 s).1 this).1 r⟩
theorem artin_galois_eq_lem_5626 (lv : PureShimura.F.CanonicalHeights) (red : IsArtinGaloisExistsPred504) (idx : AbelianHeightsNs16.IsMatrixLinearLtPred70) : IsArtinGaloisExistsPred570 := fun D M M0 => by
  classical
  obtain ⟨c, PP, c0, h⟩ := red D
  have := ((idx D).1 M M0).2
  have := Fintype.ofFinite (D.core_arithmetic_eq_of_matrix_lem_476 1 ⧸ (D.core_arithmetic_eq_of_matrix_lem_476 M).subgroupOf (D.core_arithmetic_eq_of_matrix_lem_476 1))
  exact ⟨c, _, c0, artin_galois_prop_lem_402 lv (T := Finset.univ.image fun q : D.core_arithmetic_eq_of_matrix_lem_476 1 ⧸ (D.core_arithmetic_eq_of_matrix_lem_476 M).subgroupOf (D.core_arithmetic_eq_of_matrix_lem_476 1) => q.out⁻¹.1) h fun γ a =>
    let δ : D.core_arithmetic_eq_of_matrix_lem_476 1 := ⟨γ, MatrixLinearNs806.core_arithmetic_le_lem_6248 (one_dvd _) a⟩
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (QuotientGroup.mk δ)),
      (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk (s := (D.core_arithmetic_eq_of_matrix_lem_476 M).subgroupOf (D.core_arithmetic_eq_of_matrix_lem_476 1)) δ))) :)⟩⟩

theorem finrank_le_lem_238 {κ : Type} {d : ℕ} {x : κ → ℂ} : MatrixLinearNs2372.F.PolynomialRingsDegreesNs ⊥ d x ↔
    ∃ k : IntermediateField ℚ ℂ, FiniteDimensional ℚ k ∧ finrank ℚ k ≤ d ∧ ∀ i j, x i / x j ∈ k := by
  have e : ∀ (F : Subfield ℂ) a b, finrank ℚ (F.toIntermediateField (K := ℚ) a) =
      finrank (⊥ : Subfield ℂ) (F.toIntermediateField (K := (⊥ : Subfield ℂ)) b) := fun F a b => Algebra.finrank_eq_of_equiv_equiv
    (.ofBijective (Rat.castHom (⊥ : Subfield ℂ)) ⟨RingHom.injective _, fun x => by
      obtain ⟨q, hq⟩ := (bot_le (a := (Rat.castHom ℂ).fieldRange)) x.2
      exact ⟨q, Subtype.ext (by simpa using hq)⟩⟩) (.refl _) (Subsingleton.elim _ _)
  constructor
  · rintro ⟨L, f, l, h⟩
    have : _ = finrank (⊥ : Subfield ℂ) L := e L.toSubfield (fun q => SubfieldClass.ratCast_mem _ q) L.algebraMap_mem
    exact ⟨_, Module.finite_of_finrank_pos (this ▸ Module.finrank_pos), this.trans_le l, fun i j => h j i⟩
  · rintro ⟨k, f, l, h⟩
    have : finrank ℚ k = _ := e k.toSubfield k.algebraMap_mem fun x => (bot_le (a := k.toSubfield)) x.2
    exact ⟨_, Module.finite_of_finrank_pos (this ▸ Module.finrank_pos), this.symm.trans_le l, fun i j => h j i⟩

theorem finrank_prop_lem_8 (f1 : MatrixLinearNs790.PolynomialRingsNs1186) {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) {M d : ℕ} (M0 : 0 < M) (LinearRecurrenceNs110 : 3 ∣ M) {p} (m : p ∈ D.X) (h : MatrixLinearNs2372.F.PolynomialRingsDegreesNs ⊥ d (C.θ M p)) :
    MatrixLinearNs2372.F.PolynomialRingsDegreesNs ⊥ (finrank ℚ ℚ⟮C.ζ M⟯ * finrank ℚ ℚ⟮C.ζ 3⟯ * d) (C.θ 3 p) := by
  obtain ⟨k, f, l, h⟩ := finrank_le_lem_238.1 h
  obtain ⟨B, z⟩ := C.base M M0 LinearRecurrenceNs110
  obtain ⟨B', z'⟩ := C.base 3 three_pos dvd_rfl
  have := adjoin.finiteDimensional z.isIntegral
  have := adjoin.finiteDimensional z'.isIntegral
  obtain ⟨k', f', -, l', h'⟩ := f1 (ℚ⟮C.ζ M⟯ ⊔ ℚ⟮C.ζ 3⟯ ⊔ k) _ (fun i : _ × _ => C.θ 3 p i.1 / C.θ 3 p i.2) {_} fun σ s => by
    obtain ⟨e1, e2⟩ := C.ex M σ M0 LinearRecurrenceNs110 (s _ (SetLike.le_def.1 (le_sup_of_le_left le_sup_left) (mem_adjoin_simple_self _ _)))
    obtain ⟨y, u, a, b⟩ := e1 p m
    obtain ⟨-, m', t, t0, e⟩ := e2 p y u a b
    obtain ⟨j, ideal_zmod_eventually_lem⟩ := Function.ne_iff.1 (B.model.ne p m)
    replace ideal_zmod_eventually_lem : C.θ M p j ≠ 0 := ideal_zmod_eventually_lem
    obtain ⟨γ, g, e'⟩ := (B.sep p m y m').1 ⟨t * (σ (C.θ M p j) / C.θ M p j), mul_ne_zero t0 (div_ne_zero (σ.map_ne_zero_iff.2 ideal_zmod_eventually_lem) ideal_zmod_eventually_lem),
      e.trans (funext fun i => by
        rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc, div_mul_comm, ← s _ (le_sup_right (b := k) (h i j)),
          ← map_mul, div_mul_cancel₀ _ ideal_zmod_eventually_lem])⟩
    exact Finset.mem_singleton.2 (funext fun i => (map_div₀ σ _ _).trans ((core_arithmetic_eq_lem_20128 ((C.ex 3 σ three_pos dvd_rfl (s _ (SetLike.le_def.1
      (le_sup_of_le_left le_sup_right) (mem_adjoin_simple_self _ _)))).2 p y u a (C.wf _ _ _ _ a).2.2.1).2.2 i.1 i.2).symm.trans
        (core_arithmetic_eq_lem_20128 ((B'.sep p m y m').2 ⟨γ, MatrixLinearNs806.core_arithmetic_le_lem_6248 LinearRecurrenceNs110 g, e'⟩) i.1 i.2)))
  exact finrank_le_lem_238.2 ⟨k', f', (l'.trans_eq (mul_one _)).trans ((finrank_sup_le _ _).trans (Nat.mul_le_mul (finrank_sup_le _ _) l)),
    fun i j => h' (i, j)⟩

theorem artin_galois_prop_of_finrank_lem_6 (f1 : MatrixLinearNs790.PolynomialRingsNs1186) (t0 : IsAbsIffPred22) {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) {M c k e b : ℕ} (M0 : 0 < M) (LinearRecurrenceNs110 : 3 ∣ M)
    (h : ∀ d, ∀ p ∈ D.X, MatrixLinearNs2372.F.PolynomialRingsDegreesNs ⊥ d (C.θ 3 p) → ∃ N ≤ c * d ^ k, D.IsMatrixLinearExistsPred94 (D.matrixLinearDef_428 p) N)
    (he : finrank ℚ ℚ⟮C.ζ M⟯ * finrank ℚ ℚ⟮C.ζ 3⟯ ≤ e) (hb : c * e ^ k + k ≤ b) : IsArtinGaloisExistsPred138 D M (C.θ M) b := fun d p m a => by
  obtain ⟨N, l, x⟩ := h _ p m (finrank_prop_lem_8 f1 C M0 LinearRecurrenceNs110 m a)
  obtain ⟨L, f, d0, -⟩ := a
  refine ⟨N, l.trans ?_, (((t0 D M _ _ _ M0 LinearRecurrenceNs110 (C.base M M0 LinearRecurrenceNs110).1).2 p m).2.2 N).2
    ((((t0 D 3 _ _ _ three_pos dvd_rfl (C.base 3 three_pos dvd_rfl).1).2 p m).2.2 N).1 x)⟩
  rw [mul_pow, ← mul_assoc]
  exact Nat.mul_le_mul ((Nat.mul_le_mul_left c (Nat.pow_le_pow_left he k)).trans (le_of_add_le_left hb))
    (Nat.pow_le_pow_right (Module.finrank_pos.trans_le d0) (le_of_add_le_right hb))
theorem artin_galois_eq_lem_3436 (f1 : MatrixLinearNs790.PolynomialRingsNs1186) (t0 : IsAbsIffPred22) : IsArtinGaloisExistsPred512 := fun S artinGaloisDef_132 D _ M0 LinearRecurrenceNs110 =>
  let ⟨_, _, h⟩ := artinGaloisDef_132 D
  ⟨_, fun _ => artin_galois_prop_of_finrank_lem_6 f1 t0 (S.C D) M0 LinearRecurrenceNs110 h le_rfl⟩

end PureShimuraBounds.F.PolynomialRingsNs632
