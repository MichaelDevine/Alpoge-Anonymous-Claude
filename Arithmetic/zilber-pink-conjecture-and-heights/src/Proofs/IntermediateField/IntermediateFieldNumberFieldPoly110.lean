import Proofs.IntermediateField.IntermediateFieldPolyMatrixLe6
import Proofs.Padic.PadicPolyMatrixLe
import Proofs.Matrix.MatrixSubmoduleComplex18
import Proofs.Matrix.MatrixDetFinrankIff2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.aux_sym_4990
open Matrix Polynomial NumberField
open E (AuxStruct297)
open aux_sym_7836 (aux_sym_10647)
open W (aux_sym_816)
open aux_sym_10278 (aux_sym_9701)

section
variable {a b c : Type} {p q n m k : ℕ}
theorem aux_lem_29046 [Fintype b] {A : Matrix a b ℂ} {B : Matrix b c ℂ} (x : AuxNs5577 p A) (y : AuxNs5577 q B) : AuxNs5577 (p * q) (A * B) := fun i j => by
  rw [Nat.cast_mul, mul_smul, ← Matrix.mul_smul, ← Matrix.smul_mul]
  exact IsIntegral.sum _ fun k _ => (x i k).mul (y k j)
theorem aux_lem_13290 {A : Matrix a b ℂ} (x : AuxNs5577 q A) (σ : aux_sym_5908) : AuxNs5577 q (A.map σ) := fun i j => by
  simpa using (x i j).map (σ : ℂ →+* ℂ).toIntAlgHom
theorem sum_mem_of_matrix_complex_lem {ι : Type} {s : Finset ι} {A : ι → Matrix a b ℂ} (x : ∀ i ∈ s, AuxNs5577 q (A i)) : AuxNs5577 q (∑ i ∈ s, A i) := fun i j => by
  rw [Finset.smul_sum, Matrix.sum_apply]; exact IsIntegral.sum _ fun k m => x k m i j
theorem aux_eq_lem_15652 {A : aux_sym_5046 n ℚ} (x : AuxNs5577 q (aux_sym_9701 A)) : ∃ B, aux_sym_7836.aux_sym_3395 B = (q : ℚ) • A := by
  choose B h using fun i j => aux_lem_8280 (r := q * A i j) (by simpa [aux_sym_9701] using x i j)
  exact ⟨of B, Matrix.ext h⟩
theorem aux_eq_lem_8987 (A : Matrix (Fin n) (Fin m) ℚ) (B : Matrix (Fin m) (Fin k) ℚ) (y : aux_sym_3583 k ℝ) : aux_sym_816 A (aux_sym_816 B y) = aux_sym_816 (A * B) y :=
  (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ y) (aux_decl_370 (Rat.castHom ℝ) A B).symm)
theorem complex_iff_lem_88 {U : aux_sym_5898 n} {x : aux_sym_3583 n ℚ} : Rat.castHom ℂ ∘ x ∈ aux_sym_13 U ↔ x ∈ U :=
  ⟨fun h => aux_sym_6671.L.aux_iff_lem_1369.1 (aux_sym_6671.L.aux_lem_33201.2 fun φ => by
    simpa [Function.comp_def, aux_sym_8218] using aux_sym_6671.L.aux_lem_3956.1 h (φ ∘ₗ Complex.reLm.restrictScalars ℚ)),
  fun h => Submodule.subset_span ⟨x, h, funext fun i => Complex.ofReal_ratCast _⟩⟩
theorem aux_lem_4604 {U : aux_sym_5898 n} {V : Submodule ℂ (aux_sym_3583 n ℂ)} (h : ∀ x ∈ U, Rat.castHom ℂ ∘ x ∈ V) : aux_sym_13 U ≤ V := Submodule.span_le.2 <| by
  rintro _ ⟨x, m, rfl⟩
  exact (congrArg (· ∈ V) (funext fun i => Complex.ofReal_ratCast (x i))).mpr (h x m)
theorem aux_lem_21256 {D : AuxStruct54} {U : aux_sym_5898 D.n} (h : D.Sub U) : Lie.Sub D.L (aux_sym_13 U) := fun x p y r => by
  rw [Lie.aux_sym_1028, aux_sym_6671.L.aux_eq_lem_10312]
  refine neg_mem (aux_lem_4604 (V := (aux_sym_13 U).comap (ad D.L ℂ y).mulVecLin) (fun x p => show ad D.L ℂ y *ᵥ _ ∈ aux_sym_13 U from ?_) p)
  rw [aux_sym_6671.L.aux_eq_lem_10312]
  refine neg_mem (aux_lem_4604 (V := (aux_sym_13 U).comap (ad D.L ℂ _).mulVecLin) (fun y r => show ad D.L ℂ _ *ᵥ _ ∈ aux_sym_13 U from ?_) r)
  rw [← aux_decl_282, ← aux_sym_192]; exact complex_iff_lem_88.2 (h x p y r)
end

variable {D D₁ : AuxStruct54} {F : AuxStruct297} {ε : aux_sym_5046 D.n ℂ} {q : ℕ} (b : aux_sym_7990 D D₁ F ε q)
theorem aux_sym_9285 (σ : aux_sym_5908) : b.J'.map σ * aux_sym_9701 (aux_sym_7081 ℚ b.ι) = ε.map σ := by
  rw [← eq_of_matrix_lem_109 σ, ← aux_decl_370, show aux_sym_9701 (aux_sym_7081 ℚ b.ι) = aux_sym_7081 ℂ b.ι from Matrix.ext fun _ _ => Rat.cast_intCast _]
  have := congrArg (b.J' * ·) b.aux_sym_4775.2.2.2.1
  simp only [← Matrix.mul_assoc, b.aux_sym_4775.1, b.aux_sym_4775.2.2.1] at this
  rw [this]
theorem aux_lem_30899 {A : aux_sym_5566 D₁.n} {t : GL (Fin D.n) ℂ} (u : b.aux_sym_10408 A t.1) {p : ℕ} (p0 : 0 < p) (x : AuxNs5577 p t.1) (y : AuxNs5577 p t⁻¹.1) :
    aux_sym_10647 (q * (p * q)) A.1 := by
  have H {B : aux_sym_5046 D₁.n ℚ} {s} (e : b.J' * aux_sym_9701 B = s * b.J') (x : AuxNs5577 p s) := aux_eq_lem_15652 (A := B) (q := q * (p * q)) (by
    rw [aux_sym_5377 b (aux_sym_9701 B)]
    exact sum_mem_of_matrix_complex_lem fun σ _ => aux_lem_29046 (aux_lem_13290 b.rat.2.2.1 σ) (by rw [← eq_of_matrix_lem_109 σ, ← aux_decl_370, e]; exact aux_lem_13290 (aux_lem_29046 x b.rat.2.2.2.1) σ))
  obtain ⟨B, hB⟩ := H u.2 x
  obtain ⟨B', hB'⟩ := H (B := A⁻¹.1) (by
    rw [← Matrix.one_mul (b.J' * _), ← t.inv_mul, Matrix.mul_assoc, ← Matrix.mul_assoc t.1, ← u.2, Matrix.mul_assoc,
      show aux_sym_9701 A.1 * aux_sym_9701 A⁻¹.1 = 1 from (GeneralLinearGroup.map (Rat.castHom ℂ) A).mul_inv, Matrix.mul_one]; rfl) y
  have := b.aux_sym_10091.2.1
  exact ⟨by positivity, ((isUnit_iff_isUnit_det _).1 A.isUnit).ne_zero, B, B', hB, Matrix.coe_units_inv A ▸ hB'⟩
theorem aux_eq_lem_62 {K K' : Type} [Field K] [Field K'] (f : K →+* K') (A : aux_sym_5046 D.n K) : (b.ext K A).map f = b.ext K' (A.map f) := by
  rw [aux_sym_7990.ext, ← RingHom.mapMatrix_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RingHom.mapMatrix_apply, aux_decl_370, aux_decl_370]
  congr 1
  · exact congrArg (· * A.map f) (Matrix.ext fun _ _ => map_intCast f _)
  · exact Matrix.ext fun _ _ => map_intCast f _
theorem aux_lem_26490 (hE : auxDef_10730) (hA : coprimeNormDef) (hε : ε ∈ aux_sym_5619 D.L ℂ) (M : ℕ) (M0 : 0 < M) (aux_sym_7414 : 3 ∣ M) :
    ∀ γ ∈ D.aux_sym_5807 M, ∃ β ∈ D₁.aux_sym_5807 M, aux_sym_7081 ℚ b.ι * aux_sym_7836.aux_sym_3395 γ.1 = aux_sym_7836.aux_sym_3395 β.1 * aux_sym_7081 ℚ b.ι := fun γ m => by
  obtain ⟨a, c⟩ := (((hA D).2.1 M _ M0).2 aux_sym_7414).1 ⟨γ, m, rfl⟩
  obtain ⟨Φ, hΦ⟩ := (hE _ _ _ _ _ b hε).1 ℚ (Rat.castHom ℂ)
  have e := (hΦ ⟨_, a.1⟩).2.1
  have aux_sym_3129 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨β, p, r⟩ := (((hA D₁).2.1 M (Φ ⟨_, a.1⟩).1 M0).2 aux_sym_7414).2 ⟨((hA D₁).1 _ (Φ _).2).2.2 ⟨_, b.aux_sym_10091.2.2.1.2.2.2.1 _ aux_sym_3129, by
    rw [aux_eq_lem_8987, e, ← aux_eq_lem_8987]; exact b.aux_sym_10091.2.2.1.2.2.2.1 _ ((((hA D).1 _ a.1).2.1.1 a).2.2.2 _ aux_sym_3129)⟩, fun l => by
      have H (k : G D.L ℚ) (h : aux_sym_8736 (aux_sym_10744 l) 1 (aux_sym_8265 l k.1).1 ∧ aux_sym_8736 (aux_sym_10744 l) |‖(M : ℚ_[l])‖| ((aux_sym_8265 l k.1).1 - 1)) :
          aux_sym_8736 (aux_sym_10744 l) 1 (aux_sym_8265 l (Φ k).1).1 ∧ aux_sym_8736 (aux_sym_10744 l) |‖(M : ℚ_[l])‖| ((aux_sym_8265 l (Φ k).1).1 - 1) := by
        rw [show (aux_sym_8265 l (Φ k).1).1 = b.ext _ (aux_sym_8265 l k.1).1 from (congrArg (Matrix.map · _) (hΦ k).1).trans (aux_eq_lem_62 b _ _), aux_eq_lem_3216]
        exact ⟨aux_lem_17352 b one_pos.le h.1, aux_lem_17352 b (abs_nonneg _) h.2⟩
      refine aux_iff_lem_700.2 ⟨aux_sym_5801 _ (Φ _).2, H _ (aux_iff_lem_700.1 (c l)).2.1, ?_⟩
      simpa only [map_inv, Subgroup.coe_inv] using H ⟨_, a.1⟩⁻¹ (aux_iff_lem_700.1 (c l)).2.2⟩
  rw [← r] at e
  exact ⟨β, p, e.symm⟩

theorem of_complex_lem_455 (fx : ∀ (F : AuxStruct297) [FiniteDimensional ℚ F] z, (∀ σ : aux_sym_5908, aux_sym_9214 F σ (.refl ℂ) → σ z = z) → z ∈ F) : aux_sym_2639.auxDef_7831 := by
  intro hC hO hT hR hD hB hE hA D h_step_31792
  obtain ⟨aux_sym_10075, hT⟩ := hT D
  obtain ⟨aux_sym_2847, hR⟩ := hR D h_step_31792
  obtain ⟨q₀, q0, hC⟩ := hC D.n
  obtain ⟨aux_sym_10316, hD⟩ := hD ((D.n + q₀ + 1) ^ (D.n + q₀ + 1))
  obtain ⟨aux_sym_519, hB⟩ := hB D h_step_31792 ((D.n + q₀ + 1) ^ (D.n + q₀ + 1))
  refine ⟨aux_sym_519, (((aux_sym_10075 + 2) * aux_sym_2847 + 2) * aux_sym_10316 + 2) * aux_sym_519 + ((aux_sym_10075 + 2) * aux_sym_2847 + (((aux_sym_10075 + 2) * aux_sym_2847 + 2) * aux_sym_10316 + 2) * aux_sym_519) + 1, fun y U B am aux_sym_9054 aux_sym_4537 => ?_⟩
  obtain ⟨x, 𝔱, δ, tr, le⟩ := hT y U B am aux_sym_9054 aux_sym_4537
  obtain ⟨R, q, hq, aux_sym_638, dg, aux_sym_4713⟩ := hR _ _ _ _ _ _ _ tr
  obtain ⟨P0, r1, r2⟩ := complex_norm_iff_of_poly_lem (minpoly.ne_zero_of_finite ℚ δ) q0 aux_sym_4713
  obtain ⟨M, aux_sym_8077⟩ : ∃ M : AuxStruct297, M = .adjoin ℚ ((minpoly ℚ δ * (X ^ q₀ - C 1)).rootSet ℂ) := ⟨_, rfl⟩
  obtain ⟨⟨S, aux_sym_5370, hS⟩, fd, rk, cm⟩ := aux_sym_4696 (d := D.n + q₀) P0 (natDegree_mul_le.trans (by
    rw [natDegree_X_pow_sub_C]; omega)) aux_sym_638.pt.2.1 r2 aux_sym_8077
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ q₀ := ⟨_, Complex.isPrimitiveRoot_exp q₀ q0.ne'⟩
  have h_step_45437 : ζ ∈ M := aux_sym_8077 ▸ IntermediateField.subset_adjoin _ _ ((r1 ζ).2 (.inr hζ.pow_eq_one))
  have h_step_45514 (j) : matrixComplexDef_135 M (R.π j) := fun a c => aux_sym_8077 ▸ IntermediateField.adjoin.mono ℚ _ _ (fun z m => (r1 z).2 (.inl m)) ((aux_sym_638.pr j).2.2.1 a c)
  have h_step_3633 := hζ.ne_zero q0.ne'
  have h_step_47219 (k : ℤ) : IsIntegral ℤ (ζ ^ k) := IsIntegral.of_pow q0 (by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, hζ.pow_eq_one, _root_.one_zpow]; exact isIntegral_one)
  obtain ⟨F, h_step_53559, mF⟩ : ∃ F : AuxStruct297, F ≤ M ∧ ∀ z, z ∈ F ↔ z ∈ M ∧ star z = z := ⟨M ⊓ aux_sym_9391, inf_le_left, fun _ => Iff.rfl⟩
  have aux_sym_4532 {A : aux_sym_5046 D.n ℂ} (p : matrixComplexDef_135 M A) (r : A.map (starRingAut : aux_sym_5908) = A) : matrixComplexDef_135 F A := fun a c => (mF _).2 ⟨p a c, congrFun (congrFun r a) c⟩
  haveI : FiniteDimensional ℚ F := .of_injective (IntermediateField.inclusion h_step_53559).toLinearMap (IntermediateField.inclusion h_step_53559).injective
  haveI : NumberField F := ⟨⟩
  haveI : NumberField M := ⟨⟩
  have πs (j) : (R.π j).map (starRingAut : aux_sym_5908) = R.π (R.aux_sym_6568 j) := (aux_sym_638.pr j).2.2.2.2.1
  have aux_sym_6776 : aux_sym_13 𝔱 ≤ aux_sym_13 U := Submodule.span_mono (Set.image_mono le)
  have aux_sym_6682 {a} (m : a ∈ aux_sym_13 U) := eq_zero_of_submodule_lem_3 R (fun s p => aux_lem_21256 am.2.1 s (aux_sym_6776 p)) m
  obtain ⟨i⟩ : Nonempty (Fin R.m) := not_isEmpty_iff.1 fun e => h_step_31792.1 (aux_sym_3596 Complex.ofRealHom (((aux_sym_6671.L.aux_eq_zero_lem_300 D.mem
    (aux_eq_lem_4159 fun a => ((R.aux_sym_7358 _ (aux_lem_13630 R le_rfl e.elim)).1 _ (aux_lem_13630 R le_rfl e.elim)).trans (zero_mulVec a).symm))).trans (aux_decl_40 _).symm))
  obtain ⟨ε, hε, e1, e2, aux_sym_7858⟩ := aux_eq_lem_5733 R D.mem i
  have h_step_3313 {j} (h : ε *ᵥ R.z j = R.z j) : ε * R.π j = R.π j := aux_eq_lem_4159 fun a => by
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 ((R.dec a).2 j)
    rw [← mulVec_mulVec, ← ht, mulVec_smul, h]
  have aux_sym_755 (σ : aux_sym_5908) (g : aux_sym_9214 F σ (.refl ℂ)) : ε * ε.map σ = ε := (aux_sym_7858 _ (aux_lem_18597 σ hε) 1 (by
    have p : (R.π i + R.π (R.aux_sym_6568 i)) *ᵥ R.z i = R.z i := by
      rw [add_mulVec, (R.aux_sym_3763 i).2.1, (R.aux_sym_3763 i).2.2.1 _ fun e => by have := aux_eq_lem_2659 R i i; rw [e, (R.co i).2.1] at this; omega, add_zero]
    have r : (R.π i + R.π (R.aux_sym_6568 i)).map σ = R.π i + R.π (R.aux_sym_6568 i) := eq_of_matrix_complex_lem_172 (aux_sym_4532 (A := R.π i + R.π (R.aux_sym_6568 i)) (fun a c => add_mem (h_step_45514 _ a c) (h_step_45514 _ a c)) (by
      rw [Matrix.map_add _ (map_add _), πs, πs, aux_lem_26011 R i, add_comm])) g
    rw [one_smul, ← p, mulVec_mulVec, ← r, ← aux_decl_370, mul_add, h_step_3313 e1, h_step_3313 e2])).trans (one_smul _ _)
  obtain ⟨D₁, Y, n1, hY, ⟨b⟩⟩ := hB F ε ⟨inferInstance, fun z m σ => ⟨(mF _).2 ⟨(cm z (h_step_53559 m) σ).1, by
      rw [← (cm z (h_step_53559 m) σ).2, ((mF z).1 m).2]⟩, ((mF z).1 m).2⟩⟩ ((LinearMap.finrank_le_finrank_of_injective
      (f := (IntermediateField.inclusion h_step_53559).toLinearMap) (IntermediateField.inclusion h_step_53559).injective).trans rk)
    (fun a c => fx F _ fun σ g => congrFun (congrFun (show ε.map σ = ε by
      rw [← aux_sym_755 σ.symm fun z m => σ.symm_apply_eq.2 (g z m).symm, aux_decl_370, aux_lem_16800, aux_lem_28480 D (aux_lem_18597 σ hε) hε, aux_sym_755 σ g,
        aux_sym_755 σ.symm fun z m => σ.symm_apply_eq.2 (g z m).symm]) a) c) (aux_sym_755 _ aux_lem_13693)
    (fun z => (R.aux_sym_3763 i).1 (by rw [← e1, z, zero_mulVec])) hε fun ω c => (aux_eq_lem_16549 R (fun s _ => c s) i).2.imp (aux_sym_7858 ω c)
  have aux_sym_8275 {A : aux_sym_5046 D.n ℂ} {u : Fin R.m → ℤ} (p : ∀ s ∈ aux_sym_13 𝔱, A *ᵥ s = s) (h : ∀ j, A *ᵥ R.z j = ζ ^ u j • R.z j) : AuxNs5577 q A := fun a c => by
    rw [sum_eq_lem_233 R p h, smul_add]
    refine IsIntegral.add ((isIntegral_natCast q).mul ?_) (sum_mem_of_matrix_complex_lem (fun j _ a c => ?_) a c)
    · rw [one_apply]; split_ifs; exacts [isIntegral_one, isIntegral_zero]
    · rw [smul_comm]; exact ((h_step_47219 _).sub isIntegral_one).mul ((aux_sym_638.pr j).2.1 a c)
  have : ∀ j, ∃ A : aux_sym_5566 D₁.n, (D₁.Hom D₁ A.1 ∧ aux_sym_10647 (Y * (q * Y)) A.1) ∧ ∀ a, (a ∈ U → A.1 *ᵥ aux_sym_7081 ℚ b.ι *ᵥ a = aux_sym_7081 ℚ b.ι *ᵥ a) ∧
      (A.1 *ᵥ aux_sym_7081 ℚ b.ι *ᵥ a = aux_sym_7081 ℚ b.ι *ᵥ a → R.π j *ᵥ ε *ᵥ (Rat.castHom ℂ ∘ a) = 0 ∨ R.z j ∈ aux_sym_13 U) := fun j => by
    obtain ⟨ν, n1, aux_sym_6544⟩ : ∃ ν, (R.z j ∉ aux_sym_13 U → ¬ (q₀ : ℤ) ∣ ν ⬝ᵥ (R.A · j)) ∧ ∀ k, R.z k ∈ aux_sym_13 U → (q₀ : ℤ) ∣ ν ⬝ᵥ (R.A · k) := by
      by_cases h : R.z j ∈ aux_sym_13 U
      · exact ⟨0, fun n => absurd h n, fun _ _ => by simp⟩
      · refine (hC _ (aux_lem_11134 R) (fun j k => R.A k j) _ j (fun j k => ((R.co k).2.2 j).2) (mt (hO _ _ _ R _ ⟨_, D.mem⟩ (aux_lem_21256 am.2.1)
          (fun k m => (aux_sym_6682 (aux_lem_7480 starRingAut m) _).resolve_left ?_) j) h)).imp fun ν p => ⟨fun _ => p.1, p.2⟩
        rw [← πs, ← aux_sym_192, (R.aux_sym_3763 k).2.1, ← aux_decl_40 (starRingAut : aux_sym_5908)]; exact mt (aux_sym_3596 _) (R.aux_sym_3763 k).1
    obtain ⟨t, g, t1, t2⟩ := aux_eq_lem_12749 R ν h_step_3633
    have h_step_23122 : ∀ s ∈ aux_sym_13 U, t.1 *ᵥ s = s := fun s m => aux_lem_13630 R (W := LinearMap.eqLocus t.1.mulVecLin .id) t1 fun k =>
      (aux_sym_6682 m k).imp_right fun p => (t2 k).trans (by rw [(hζ.zpow_eq_one_iff_dvd _).2 (aux_sym_6544 k p), one_smul]; rfl)
    obtain ⟨A, u⟩ := (hE _ _ _ _ _ b hε).2.1 t g (by
      rw [sum_eq_lem_233 R t1 t2]
      refine aux_sym_4532 (fun a c => add_mem (by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]) ?_) ?_
      · rw [Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (sub_mem (zpow_mem h_step_45437 _) (one_mem _)) (h_step_45514 k a c)
      · rw [Matrix.map_add _ (map_add _), aux_sym_341]
        refine congrArg _ ((map_sum (starRingAut : aux_sym_5908).mapMatrix _ _).trans ((Finset.sum_congr rfl fun k _ => Matrix.ext fun a c => ?_).trans
          (Equiv.sum_comp (aux_lem_26011 R).toPerm _)))
        have := congrFun (congrFun (πs k) a) c
        simp [← this, aux_eq_lem_2659, dotProduct, ← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one q0.ne')])
    have fU : ∀ s ∈ aux_sym_13 U, aux_sym_9701 A.1 *ᵥ aux_sym_9701 (aux_sym_7081 ℚ b.ι) *ᵥ s = aux_sym_9701 (aux_sym_7081 ℚ b.ι) *ᵥ s := fun s m => eq_of_complex_lem_422 b fun σ => by
      rw [mulVec_mulVec, up b u, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, aux_sym_9285, ← aux_decl_370, ← (aux_iff_lem_718.1 g).2 _ hε, ← eq_of_complex_lem_505 σ s, ← aux_sym_192, ← aux_sym_192,
        ← mulVec_mulVec, h_step_23122 _ (aux_lem_7480 σ.symm m)]
    have rc {k l} (C : Matrix (Fin k) (Fin l) ℚ) (w) : Complex.ofRealHom ∘ aux_sym_816 C w = aux_sym_9701 C *ᵥ (Complex.ofRealHom ∘ w) :=
      (aux_sym_192 _ _ _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => Complex.ofReal_ratCast _))
    have aux_sym_4298 := b.aux_sym_10091.2.2.1.2.2.2.1 y am.1
    refine ⟨A, ⟨(((hA D₁).1 A u.1).2.1.1 (((hA D₁).1 A u.1).2.2 ⟨_, aux_sym_4298, ?_⟩)).2.2, aux_lem_30899 b u aux_sym_638.pt.2.1 (aux_sym_8275 t1 t2)
      (aux_sym_8275 (u := fun k => -(ν ⬝ᵥ (R.A · k))) (fun s m => aux_iff_lem_665.1 (inv_mem (aux_iff_lem_665.2 (t1 s m)))) fun k => ?_)⟩,
      fun a => ⟨fun m => aux_sym_3596 (Rat.castHom ℂ) (by rw [aux_sym_192, aux_sym_192]; exact fU _ (complex_iff_lem_88.2 m)), fun e => or_iff_not_imp_right.2 fun n => ?_⟩⟩
    · rwa [aux_sym_3596 Complex.ofRealHom (x := aux_sym_816 A.1 (aux_sym_816 _ y)) (y := aux_sym_816 _ y) (by
        rw [rc, rc]
        exact fU _ (aux_sym_6671.L.aux_lem_3956.2 fun φ => aux_sym_6671.L.aux_lem_33201.1 am.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)))]
    · rw [_root_.zpow_neg, eq_inv_smul_iff₀ (zpow_ne_zero _ h_step_3633), ← mulVec_smul, ← t2, mulVec_mulVec, t.inv_mul, one_mulVec]
    · have e' : t.1 *ᵥ ε *ᵥ (Rat.castHom ℂ ∘ a) = ε *ᵥ (Rat.castHom ℂ ∘ a) := by
        have p : b.J' * aux_sym_9701 (aux_sym_7081 ℚ b.ι) = ε := aux_sym_9285 b (.refl ℂ)
        rw [← p, ← mulVec_mulVec, mulVec_mulVec _ t.1, ← u.2, ← mulVec_mulVec]
        exact congrArg _ (by have := congrArg (Rat.castHom ℂ ∘ ·) e; simp only [aux_sym_192] at this; exact this)
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 ((R.dec (ε *ᵥ (Rat.castHom ℂ ∘ a))).2 j)
      have := congrArg (R.π j *ᵥ ·) e'
      simp only [mulVec_mulVec _ (R.π j) t.1] at this
      rw [← (aux_eq_lem_16549 R (fun s m => by rw [(aux_iff_lem_718.1 g).1, t1 s m]) j).1, ← mulVec_mulVec, ← hs, mulVec_smul, t2, smul_comm] at this
      rw [← hs]
      exact by_contra fun z => n1 n ((hζ.zpow_eq_one_iff_dvd _).1 (smul_left_injective ℂ z (this.trans (one_smul _ _).symm)))
  choose A a1 a2 using this
  have aux_sym_10091 := b.aux_sym_10091.2.2.1
  have h1 := aux_sym_9569 le_rfl hq
  have aux_sym_3415 := b.aux_sym_10091.2.1
  refine ⟨D₁, aux_sym_7081 ℚ b.ι, Y, Y * (q * Y), R.m, fun j => (A j).1, b.aux_sym_10091.1, n1, ⟨aux_sym_10091.1.imp fun _ p => ⟨p.1, p.2.1.trans aux_sym_3415, p.2.2⟩, aux_sym_10091.2⟩,
    aux_sym_1940 h1 (aux_sym_9569 (aux_sym_9569 h1 (hD M F S q rk aux_sym_5370 h_step_53559 hS)) hY), (a1 i).2.1, a1, fun a => ⟨fun m j => (a2 j a).1 m, fun h => complex_iff_lem_88.1 ?_⟩,
    aux_lem_26490 b hE hA hε⟩
  have m := aux_lem_13630 R aux_sym_6776 fun j => (a2 j a).2 (h j)
  obtain ⟨I, hI⟩ := aux_lem_32772 aux_sym_10091.2.1
  refine aux_lem_13630 R aux_sym_6776 fun j => or_iff_not_imp_right.2 fun n => ?_
  rw [← one_mulVec (_ *ᵥ _), ← aux_sym_341 (Rat.castHom ℂ), ← hI, aux_decl_370, ← mulVec_mulVec]
  refine (congrArg _ (eq_of_complex_lem_422 b fun σ => ?_)).trans (mulVec_zero _)
  have := (aux_sym_6682 (aux_lem_7480 σ m) j).resolve_right n
  rw [aux_sym_192, mulVec_mulVec, ← (aux_eq_lem_16549 R (fun s _ => aux_lem_18597 σ hε s) j).1, ← aux_sym_9285 b, show σ ∘ Rat.castHom ℂ ∘ a = Rat.castHom ℂ ∘ a from
    funext fun _ => map_ratCast σ _, ← mulVec_mulVec, ← mulVec_mulVec] at this
  exact this.trans (mulVec_zero _).symm
end aux_sym_6671.aux_sym_6929.aux_sym_4990
