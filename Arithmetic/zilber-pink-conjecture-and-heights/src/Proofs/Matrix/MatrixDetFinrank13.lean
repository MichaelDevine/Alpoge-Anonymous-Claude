import Proofs.MvPolynomial.MvpolyMatrixDet230
import Proofs.IntermediateField.IntermediateFieldMatrixDet18
import Proofs.Matrix.MatrixSubmoduleLinearMapEq25
import Proofs.Matrix.MatrixLinearMapComplexEq10

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_9823.aux_sym_10149
open Matrix aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_3000 aux_sym_6671.L
open AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv aux_sym_6058 aux_sym_3395 aux_decl_38 aux_sym_79 AuxNs104)
open aux_sym_6671.AuxNs64

section
variable {P Q : ∀ p, aux_sym_360 p → Prop} {a : ℂ}
theorem of_prime_lem_76 (h : aux_sym_1633 P) (k : ∀ p v, p.Prime → P p v → Q p v) : aux_sym_1633 Q :=
  h.imp fun _ a => ⟨a.1, fun p c d V l l' => k p _ c (a.2 p c d V l l')⟩
theorem aux_lem_22987 (h : aux_sym_1633 P) (k : aux_sym_1633 Q) : aux_sym_1633 fun p v => P p v ∧ Q p v :=
  let ⟨M, a, b⟩ := h; let ⟨N, c, d⟩ := k
  ⟨M * N, Nat.mul_pos a c, fun p i j V l l' => ⟨b p i (mt (·.mul_right N) j) V l l', d p i (mt (·.mul_left M) j) V l l'⟩⟩
theorem aux_lt_lem_1050 (N : ℕ) : aux_sym_1633 fun p _ => N < p := ⟨_, N.factorial_pos, fun _ c d _ _ _ => not_le.1 (mt c.dvd_factorial.2 d)⟩
theorem aux_lem_13018 {ι : Type} [Finite ι] {P : ι → ∀ p, aux_sym_360 p → Prop} (h : ∀ i, aux_sym_1633 (P i)) : aux_sym_1633 fun p v => ∀ i, P i p v := by
  have := Fintype.ofFinite ι
  choose N a b using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => a i, fun p c d V l l' i =>
    b i p c (mt (·.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i))) d) V l l'⟩
theorem aux_mem_lem_996 (h : a ∈ aux_sym_4014) : aux_sym_1633 fun _ v => a ∈ v.V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (mem_algebraicClosure_iff.1 h)).exists_integral_multiple
  refine ⟨d.natAbs, Int.natAbs_pos.2 d0, fun p a b V _ l => ?_⟩
  obtain ⟨y, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (i.tower_top (A := V))
  have := aux_sym_4613 (v := ⟨V, l⟩) (show algebraMap V ℂ y ∈ V from y.2)
  rw [e, zsmul_eq_mul, map_mul, eq_of_prime_lem_144 a (mt Int.natCast_dvd.1 b), one_mul] at this
  exact aux_mem_lem_1664 this
theorem of_matrix_complex_lem_122 {l m : Type} [Finite l] [Finite m] {A : Matrix l m ℂ} (h : AuxNs133 aux_sym_4014.toSubalgebra.toSubring A) : aux_sym_1633 fun _ v => AuxNs133 v.V.toSubring A :=
  aux_lem_13018 fun i => aux_lem_13018 fun j => aux_mem_lem_996 (h i j)
theorem complex_mem_of_submodule_lem {n : ℕ} {S : Set (aux_sym_5046 n ℚ)} {X} (h : X ∈ Submodule.span ℚ S) : aux_sym_1633 fun _ v => ∀ A B : aux_sym_5046 n ℂ,
    (∀ s ∈ S, AuxNs133 v.V.toSubring (A * aux_decl_38 s * B)) → AuxNs133 v.V.toSubring (A * aux_decl_38 X * B) := by
  induction h using Submodule.span_induction with
  | mem x m => exact of_prime_lem_76 (aux_lt_lem_1050 0) fun _ _ _ _ _ _ k => k x m
  | zero => exact of_prime_lem_76 (aux_lt_lem_1050 0) fun _ _ _ _ _ _ _ _ _ => by simp
  | add x y _ _ a b =>
    refine of_prime_lem_76 (aux_lem_22987 a b) fun _ _ _ c A B k => ?_
    rw [show aux_decl_38 (x + y) = aux_decl_38 x + aux_decl_38 y from map_add (Rat.castHom ℂ).mapMatrix x y, mul_add, add_mul]
    exact (c.1 A B k).add (c.2 A B k)
  | smul t x _ a =>
    refine of_prime_lem_76 (aux_lem_22987 a (aux_mem_lem_996 (SubfieldClass.ratCast_mem aux_sym_4014 t))) fun _ _ _ c A B k => ?_
    rw [show aux_decl_38 (t • x) = (t : ℂ) • aux_decl_38 x from Matrix.ext fun _ _ => Rat.cast_mul _ _, mul_smul_comm, smul_mul_assoc]
    exact (c.1 A B k).smul c.2
end

theorem finrank_submodule_eq_zero_of_det_lem {n p : ℕ} [Fact p.Prime] {F : Type} [Field F] [DecidableEq F] (ι : ZMod p →+* F) {ω K : aux_sym_5046 n (ZMod p)} {E E' : aux_sym_5046 n F}
    {a : Fin n → F} (s : F) (i : E' * E = 1) (e : ω.map ι = E * diagonal a * E') (c : Fintype.card {j // a j = s} ≤ 3)
    (aux_sym_4960 : ωᵀ * K = K * ω) (k : K.det ≠ 0) : ∃ W : Submodule (ZMod p) (aux_sym_3583 n (ZMod p)), Module.finrank (ZMod p) W ≤ 3 ∧
      (∀ x ∈ W, (∀ y ∈ W, x ⬝ᵥ K *ᵥ y = 0) → x = 0) ∧ ∀ x, ι ∘ (ω *ᵥ x) = s • ι ∘ x → x ∈ W := by
  by_cases h : s ∈ ι.fieldRange
  swap
  · refine ⟨⊥, by simp, fun x m _ => m, fun x q => funext fun j => by_contra fun n => h ⟨(ω *ᵥ x) j / x j, ?_⟩⟩
    rw [map_div₀, div_eq_iff ((map_ne_zero ι).2 n)]
    exact congrFun q j
  obtain ⟨t, rfl⟩ := h
  have i' := mul_eq_one_comm.1 i
  have m : ∀ d d' : Fin n → F, E * diagonal d * E' * (E * diagonal d' * E') = E * diagonal (fun j => d j * d' j) * E' := fun d d' => by
    rw [← diagonal_mul_diagonal]; simp only [mul_assoc]; rw [← mul_assoc E', i, one_mul]
  have o : (ω - t • 1).map ι = E * diagonal (fun j => a j - ι t) * E' := by
    rw [← diagonal_sub, mul_sub, sub_mul, ← e, ← smul_one_eq_diagonal, mul_smul_comm, smul_mul_assoc, mul_one, i']
    ext x y; simp [one_apply, apply_ite ι]
  have pr : ∀ {l : Type} (X : Matrix (Fin n) l (ZMod p)), (ω - t • 1) * X = 0 →
      E * diagonal (fun j => if a j = ι t then 1 else 0) * E' * X.map ι = X.map ι := fun X z => by
    have := congrArg (fun Y : Matrix _ _ _ => (E * diagonal (fun j => (a j - ι t)⁻¹) * E' : Matrix _ _ _) * (Y.map ι : Matrix _ _ F)) z
    simp only [Matrix.map_mul, o, ← Matrix.mul_assoc _ _ (X.map ι), m, Matrix.map_zero _ (map_zero ι), Matrix.mul_zero] at this
    rw [← add_zero (_ * X.map ι), ← this, ← Matrix.add_mul, ← add_mul, ← mul_add, diagonal_add, show diagonal _ = 1 from congrArg _
      (funext fun j => by by_cases q : a j = ι t <;> simp [q, sub_eq_zero]), mul_one, i', Matrix.one_mul]
  refine ⟨LinearMap.ker (ω - t • 1).mulVecLin, ?_, fun x hx q => ?_, fun x q => ?_⟩
  · set W := LinearMap.ker (ω - t • 1).mulVecLin
    let b := Module.finBasis (ZMod p) W
    obtain ⟨g, r⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
    have u := congrArg (fun f => (LinearMap.toMatrix b b f).map ι) r
    simp only [LinearMap.toMatrix_comp b (Pi.basisFun _ _) b, LinearMap.toMatrix_id, Matrix.map_mul, Matrix.map_one _ (map_zero ι) (map_one ι)] at u
    rw [← pr (LinearMap.toMatrix b _ W.subtype) (Matrix.ext fun x y => by
      simpa [mul_apply, LinearMap.toMatrix_apply, mulVec, dotProduct] using congrFun (show (ω - t • 1) *ᵥ _ = 0 from (b y).2) x)] at u
    have := congrArg rank u
    rw [rank_one, Fintype.card_fin] at this
    refine this ▸ (rank_mul_le_right _ _).trans ((rank_mul_le_left _ _).trans ((rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_)))
    simpa [rank_diagonal] using c
  · have d : LinearMap.ker (ω - t • 1).mulVecLin ⊔ LinearMap.range (ω - t • 1).mulVecLin = ⊤ :=
      Submodule.eq_top_of_disjoint _ _ ((add_comm _ _).trans (LinearMap.finrank_range_add_finrank_ker _)).ge (Submodule.disjoint_def.2 (by
        rintro _ z ⟨y, rfl⟩
        have := pr ((ω - t • 1) * replicateCol Unit y) (by
          rw [← replicateCol_mulVec, ← replicateCol_mulVec]; exact (congrArg _ z).trans replicateCol_zero)
        rw [Matrix.map_mul, ← Matrix.mul_assoc, congrArg (_ * ·) o, m, show diagonal _ = 0 from (congrArg _ (funext fun j => by
          by_cases q : a j = ι t <;> simp [q])).trans diagonal_zero, mul_zero, zero_mul, Matrix.zero_mul, ← Matrix.map_mul] at this
        exact funext fun j => ι.injective ((congrFun₂ this j ()).symm.trans (map_zero ι).symm)))
    refine eq_zero_of_vecMul_eq_zero k (dotProduct_eq_zero _ fun y => ?_)
    obtain ⟨w, hw, _, ⟨z, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (d.ge (Submodule.mem_top (x := y)))
    rw [← dotProduct_mulVec, mulVec_add, dotProduct_add, q w hw, zero_add, mulVecLin_apply, mulVec_mulVec,
      show K * (ω - t • 1) = (ω - t • 1)ᵀ * K by simp [mul_sub, sub_mul, aux_sym_4960], ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
      show (ω - t • 1) *ᵥ x = 0 from hx, zero_dotProduct]
  · exact funext fun j => ι.injective (by simpa [sub_mulVec, smul_mulVec, sub_eq_zero] using congrFun q j)

variable {D : AuxStruct54} {𝔱 : aux_sym_5898 D.n} {ρ : aux_sym_9152 D 𝔱} {p M d : ℕ} {v : aux_sym_360 p} {σ : Fin ρ.r} {β β' δ : aux_sym_5046 D.n ℚ} {γ : aux_sym_5527 D.n}
theorem aux_eq_lem_6841 {R : Type} [CommRing R] {z : aux_sym_5046 D.n R} (h : ∀ t, z * ad D.L R t = ad D.L R t * z) : zᵀ * aux_sym_9261 D.L R = aux_sym_9261 D.L R * z := by
  have e : ∀ t, ad D.L R (z *ᵥ t) = z * ad D.L R t := fun t => ext_iff_mulVec.2 fun w => by
    rw [aux_eq_lem_10312, mulVec_mulVec, ← h, ← mulVec_mulVec, ← mulVec_mulVec, aux_eq_lem_10312 t, mulVec_neg]
  exact aux_lem_10768 fun a b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose, trace_eq_lem_82, trace_eq_lem_82, e, e, h a, mul_assoc]
theorem aux_eq_lem_11208 (ρ : aux_sym_9152 D 𝔱) (R : Type) [CommRing R] : (ρ.ω.map Int.cast)ᵀ * aux_sym_9261 D.L R = aux_sym_9261 D.L R * ρ.ω.map Int.cast := by
  have := congrArg (Int.castRingHom R).mapMatrix (aux_eq_lem_6841 ρ.aux_sym_5619.2.1)
  rw [map_mul, map_mul] at this
  exact this
open aux_sym_2902.AuxNs4837 in
theorem aux_eq_lem_8355 (aux_sym_2616 : aux_sym_2902.aux_sym_10335) (d : 3 ∣ M) (h : γ ∈ D.aux_sym_5807 M) {z : aux_sym_5046 D.n ℤ} (c : ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) : γ.1 * z = z * γ.1 := by
  obtain ⟨a, b⟩ := ((aux_lem_8125 D M).1 γ).1 h
  have k : ∀ z, aux_sym_3535 (fun _ => γ.1) z (γ.1 * z * γ⁻¹.1) := fun z N _ => by rw [← map_mul, ← map_mul, mul_assoc _ _ γ.1, γ.inv_mul, mul_one]
  have := aux_eq_lem_15107 aux_sym_2616 (aux_lem_13689 D.mem) (u' := fun _ => γ⁻¹.1) (fun _ _ _ _ => aux_sym_2902.aux_sym_6933) (fun _ _ => γ.mul_inv ▸ aux_sym_2902.aux_sym_6933) (aux_sym_2902.aux_sym_9260 d b)
    {z | ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z} (fun z c => ⟨aux_eq_lem_3348 (aux_eq_lem_3720 c) _, _, fun x => ?_, k z⟩) z c _ (k z)
  · conv_rhs => rw [← this, mul_assoc, γ.inv_mul, mul_one]
  · rw [mul_assoc, L.aux_sym_10576.aux_decl_130 a.1 γ.mul_inv x, ← mul_assoc, mul_assoc _ z, c, ← mul_assoc, a.1, mulVec_mulVec, γ.mul_inv, one_mulVec,
      mul_assoc _ _ z, mul_assoc]
theorem aux_eq_lem_12538 (γ : aux_sym_5527 D.n) : (aux_sym_3395 γ.1)⁻¹ = aux_sym_3395 γ⁻¹.1 := inv_eq_right_inv (aux_eq_lem_10532 γ).1
theorem aux_lem_11085 (h : γ ∈ D.aux_sym_5807 M) : aux_sym_10430 D D 1 (aux_sym_3395 γ.1) := by
  have k : ∀ γ ∈ D.aux_sym_5807 M, D.Hom D (aux_sym_3395 γ.1) := fun γ h => ((aux_lem_8125 D M).2 γ (((aux_lem_8125 D M).1 γ).1 h).1).2.2
  rw [aux_iff_lem_2089, aux_eq_lem_12538, Nat.cast_one, one_smul, one_smul]
  exact ⟨one_pos, (aux_eq_lem_10532 γ).1, k γ h, k _ (inv_mem h), ⟨_, rfl⟩, _, rfl⟩
theorem aux_sym_6386 {n : ℕ} (A : aux_sym_5046 n ℤ) : aux_decl_38 (aux_sym_3395 A) = A.map Int.cast := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem aux_lem_15355 {n : ℕ} {S : Subring ℂ} (A : aux_sym_5046 n ℤ) : AuxNs133 S (aux_decl_38 (aux_sym_3395 A)) := aux_sym_6386 A ▸ fun _ _ => intCast_mem S _
theorem aux_sym_10874 : β ∈ ρ.H v.V p M σ ↔ aux_sym_10430 D D p β ∧ Eqv p M β 1 ∧ Commute β (aux_sym_3395 ρ.ω) ∧
    AuxNs133 v.V.toSubring ((ρ.ω.map Int.cast - ρ.a σ • 1) * aux_decl_38 β) ∧ ¬ AuxNs133 v.V.toSubring (aux_decl_38 β) := by
  simp only [AuxNs133, not_forall]; rfl
theorem aux_eq_lem_5048 (h : Commute β (aux_sym_3395 ρ.ω)) : (ρ.ω.map Int.cast - ρ.a σ • 1) * aux_decl_38 β = aux_decl_38 β * (ρ.ω.map Int.cast - ρ.a σ • 1) := by
  rw [← aux_sym_6386, sub_mul, mul_sub, ← aux_eq_lem_12289, ← aux_eq_lem_12289, h.eq, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
theorem aux_lem_7938 (h : aux_sym_10430 D D d β) {z} (c : Commute β z) : Commute β⁻¹ z := show β⁻¹ * z = z * β⁻¹ by
  linear_combination (norm := noncomm_ring) aux_eq_lem_14076 h * z * β⁻¹ - β⁻¹ * z * aux_eq_lem_8832 h - β⁻¹ * c.eq * β⁻¹
theorem aux_eq_lem_1869 (h : aux_sym_10430 D D d β) : aux_sym_9261 D.L ℂ * aux_decl_38 β⁻¹ = (aux_decl_38 β)ᵀ * aux_sym_9261 D.L ℂ := by
  conv_lhs => rw [← (aux_lem_11211 h).aux_sym_9261 (aux_eq_lem_4216 h), mul_assoc, aux_eq_lem_4216 h, mul_one]
theorem aux_lem_10885 {S : Subring ℂ} : AuxNs133 S (aux_sym_9261 D.L ℂ) := fun _ _ => intCast_mem _ _
section
variable (k : (aux_sym_9261 D.L ℂ).det⁻¹ ∈ v.V)
include k
theorem aux_sym_5653 {X : aux_sym_5046 D.n ℂ} (h : AuxNs133 v.V.toSubring (aux_sym_9261 D.L ℂ * X)) : AuxNs133 v.V.toSubring X := fun i j =>
  aux_lem_10885.aux_sym_3958 (x := fun i => X i j) k (inv_mul_cancel₀ (det_ne_zero_lem_7 D.mem)) (fun i => h i j) i
theorem aux_mem_lem_2489 (h : β ∈ ρ.H v.V p M σ) : β⁻¹ ∈ ρ.H v.V p M σ := by
  obtain ⟨a, b, c, e, n⟩ := aux_sym_10874.1 h
  refine aux_sym_10874.2 ⟨aux_lem_33225 a, aux_lem_5075 ?_, aux_lem_7938 a c, aux_sym_5653 k ?_, fun m => n (aux_sym_5653 k ?_)⟩
  · have := aux_lem_1844 (j := 1) ((pow_one p).symm ▸ (aux_iff_lem_2089.1 a).2.2.2.2.2) b
    rwa [aux_eq_lem_14076 a, mul_one] at this
  · rw [aux_eq_lem_5048 (aux_lem_7938 a c), ← mul_assoc, aux_eq_lem_1869 a, mul_assoc, show aux_sym_9261 D.L ℂ * (ρ.ω.map Int.cast - ρ.a σ • 1) =
      (ρ.ω.map Int.cast - ρ.a σ • 1)ᵀ * aux_sym_9261 D.L ℂ by simp [mul_sub, sub_mul, aux_eq_lem_11208], ← mul_assoc, ← transpose_mul]
    exact AuxNs133.mul (fun i j => e j i) aux_lem_10885
  · rw [← aux_eq_lem_11144 a, aux_eq_lem_1869 (aux_lem_33225 a)]
    exact AuxNs133.mul (fun i j => m j i) aux_lem_10885
theorem aux_lem_28235 (h : β ∈ ρ.H v.V p M σ) (m : ∀ i, AuxNs133 v.V.toSubring (aux_decl_38 β⁻¹ * aux_decl_38 (ad D.L ℚ (Pi.single i 1)) * aux_decl_38 β)) : False := by
  refine (aux_sym_10874.1 (aux_mem_lem_2489 k h)).2.2.2.2 (aux_sym_5653 k fun i j => ?_)
  have e := m j
  rw [show aux_decl_38 (ad D.L ℚ _) = _ from aux_eq_lem_10227 (Rat.castHom ℂ) _, ← (aux_lem_11211 (aux_lem_33225 h.1)).aux_eq_lem_13733 (aux_eq_lem_10626 h.1),
    show Rat.castHom ℂ ∘ Pi.single j 1 = Pi.single j 1 from funext fun a => by simp [Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]] at e
  rw [show (aux_sym_9261 D.L ℂ * aux_decl_38 β⁻¹) i j = Pi.single i 1 ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ aux_decl_38 β⁻¹ *ᵥ Pi.single j 1 by simp [mul_apply, mulVec, dotProduct, Pi.single_apply], trace_eq_lem_82]
  refine sum_mem fun y _ => (AuxNs133.ad fun z => ?_).mul e y y
  rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
end
theorem aux_lem_4168 (aux_sym_2616 : aux_sym_2902.aux_sym_10335) (d : 3 ∣ M) (g : γ ∈ D.aux_sym_5807 M) (h : β ∈ ρ.H v.V p M σ) : aux_sym_3395 γ.1 * β ∈ ρ.H v.V p M σ := by
  obtain ⟨a, b, c, e, n⟩ := aux_sym_10874.1 h
  have o : Commute (aux_sym_3395 γ.1) (aux_sym_3395 ρ.ω) := (aux_eq_lem_7136 ..).symm.trans ((congrArg aux_sym_3395 (aux_eq_lem_8355 aux_sym_2616 d g ρ.aux_sym_5619.2.1)).trans (aux_eq_lem_7136 ..))
  refine aux_sym_10874.2 ⟨one_mul p ▸ aux_lem_5129 (aux_lem_11085 g) a, aux_lem_4045 ?_ b, o.mul_left c, ?_, fun m => n ?_⟩
  · simpa only [aux_sym_1308, one_mul] using aux_lem_25132 (j := 1) ((pow_one p).symm ▸ (aux_iff_lem_2089.1 a).2.2.2.2.1) (aux_lem_14416 (((aux_lem_8125 D M).1 γ).1 g).2)
  · rw [aux_eq_lem_12289, ← mul_assoc, aux_eq_lem_5048 o, mul_assoc]; exact (aux_lem_15355 _).mul e
  · simpa only [← aux_eq_lem_12289, ← mul_assoc, ← aux_eq_lem_12538, aux_eq_lem_14076 (aux_lem_11085 g), one_mul] using (aux_lem_15355 γ⁻¹.1).mul m
theorem complex_eq_lem_572 (ρ : aux_sym_9152 D 𝔱) : ∃ (E E' : aux_sym_5046 D.n ℂ) (t : Fin D.n ≃ Fin ρ.r × Fin 3), E' * E = 1 ∧ AuxNs133 aux_sym_4014.toSubalgebra.toSubring E ∧
    AuxNs133 aux_sym_4014.toSubalgebra.toSubring E' ∧ (∀ i j, E i j = ρ.e (t j) i) ∧
      ∀ (X : aux_sym_5046 D.n ℂ) (l : _ → ℂ), (∀ i, X *ᵥ ρ.e i = l i • ρ.e i) → X = E * diagonal (l ∘ t) * E' := by
  let t := (Pi.basisFun ℂ (Fin D.n)).indexEquiv ρ.e
  let e := ρ.e.reindex t.symm
  let E : aux_sym_5046 D.n ℂ := of fun i j => e j i
  have i : e.toMatrix (Pi.basisFun ℂ _) * E = 1 := e.toMatrix_mul_toMatrix_flip (Pi.basisFun ℂ _)
  have i' := mul_eq_one_comm.1 i
  have r : ∀ j, e j = ρ.e (t j) := ρ.e.reindex_apply _
  have q : AuxNs133 aux_sym_4014.toSubalgebra.toSubring E := fun i j => mem_algebraicClosure_iff.2 (show IsAlgebraic ℚ (e j i) from r j ▸ ρ.alg _ i)
  refine ⟨E, _, t, i, q, fun a j => q.aux_sym_3958 (x := fun a => e.toMatrix (Pi.basisFun ℂ _) a j) (aux_sym_4014.inv_mem q.det)
    (inv_mul_cancel₀ (det_ne_zero_of_left_inverse i)) (fun a => (i' ▸ AuxNs133.aux_sym_62 : AuxNs133 _ (E * _)) a j) a, fun a j => congrFun (r j) a, fun X l h => ?_⟩
  rw [show E * diagonal (l ∘ t) = X * E from Matrix.ext fun a j => (mul_diagonal ..).trans ((mul_comm _ _).trans
    (congrFun (show X *ᵥ e j = l (t j) • e j from r j ▸ h _) a).symm), mul_assoc, i', mul_one]
theorem of_subring_lem_23 {S : Subring ℂ} {E E' : aux_sym_5046 D.n ℂ} (i : E' * E = 1) (a : AuxNs133 S E) (a' : AuxNs133 S E') {l : Fin D.n → ℂ} :
    AuxNs133 S (E * diagonal l * E') ↔ ∀ j, l j ∈ S := by
  refine ⟨fun h j => ?_, fun h => (a.mul fun x y => ?_).mul a'⟩
  · simpa only [← mul_assoc, i, one_mul, mul_assoc _ E' E, mul_one, diagonal_apply_eq] using (a'.mul h).mul a j j
  · rw [diagonal_apply]; split_ifs; exacts [h x, zero_mem _]

open IsLocalRing in
theorem aux_sym_5 (aux_sym_2616 : aux_sym_2902.aux_sym_10335) (aux_sym_4618 : auxDef_5158) (aux_sym_3546 : zmodPrimeDef_12) (aux_sym_10146 : finrankSubmoduleZmodDef_2) : aux_sym_4453 := fun D 𝔱 ρ M M0 aux_sym_7414 aux_sym_1530 => by
  classical
  obtain ⟨E, E', t, i, h_step_43461, h_step_4581, -, dg⟩ := complex_eq_lem_572 ρ
  have h_step_10740 := dg _ _ ρ.aux_sym_5619.2.2
  have am : ∀ {S : Subring ℂ}, AuxNs133 S E → AuxNs133 S E' → ∀ σ, ρ.a σ ∈ S := fun a a' σ => by
    have : ρ.a (t (t.symm (σ, 0))).1 ∈ _ := (of_subring_lem_23 i a a').1 (h_step_10740 ▸ aux_sym_6386 ρ.ω ▸ aux_lem_15355 ρ.ω) _
    rwa [t.apply_symm_apply] at this
  obtain ⟨N, aux_sym_3759, H⟩ := aux_lem_22987 (aux_lem_22987 (aux_lt_lem_1050 M) (aux_lem_22987 (of_matrix_complex_lem_122 h_step_43461) (of_matrix_complex_lem_122 h_step_4581))) (aux_lem_22987 (aux_lem_22987 (aux_mem_lem_996 (aux_sym_4014.inv_mem (aux_lem_10885 (D := D) (S := aux_sym_4014.toSubalgebra.toSubring)).det))
    (aux_lem_13018 fun σ => aux_lem_13018 fun τ => aux_mem_lem_996 (aux_sym_4014.inv_mem (aux_sym_4014.sub_mem (am h_step_43461 h_step_4581 σ) (am h_step_43461 h_step_4581 τ)))))
      (aux_lem_13018 fun j => complex_mem_of_submodule_lem (aux_sym_4618 D M M0 aux_sym_7414 aux_sym_1530 (Pi.single j 1))))
  refine ⟨N, aux_sym_3759, fun p hp d V l σ => ?_⟩
  obtain ⟨⟨aux_sym_7269, a, a'⟩, ⟨k, u⟩, sp⟩ := H p hp d V l l
  obtain ⟨v, rfl⟩ : ∃ v : aux_sym_360 p, v.V = V := ⟨⟨V, l⟩, rfl⟩
  have := Nat.le_of_dvd M0 aux_sym_7414
  have nu : ∀ {x : ℂ}, x ≠ 0 → x⁻¹ ∈ v.V → ¬ v.V.valuation x < 1 := fun n m h => by simpa [n] using aux_sym_10448 m h
  refine ⟨fun G _ μ Γ g r => ?_, fun _ d η η' δ co h e c ⟨⟨j, hk⟩, f, q, w⟩ => ?_⟩
  · have aux_sym_3 : ∀ g, μ g⁻¹ = (μ g)⁻¹ := fun g => (inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm
    refine ⟨fun β h => ⟨Set.mem_preimage.2 (aux_sym_3 β ▸ aux_mem_lem_2489 k h), fun γ m => ?_, by_contra fun n => aux_lem_28235 k h fun j => sp j _ _ ?_⟩, ?_⟩
    · obtain ⟨γ', b, e⟩ := (g γ).1 m
      exact Set.mem_preimage.2 (by rw [map_mul, e]; exact aux_lem_4168 aux_sym_2616 aux_sym_7414 b h)
    · rintro _ ⟨γ, m, rfl⟩
      obtain ⟨x, e⟩ := r γ m
      obtain ⟨γ', -, b⟩ := (g _).1 (by_contra fun o => n ⟨x, (g x).2 ⟨γ, m, e⟩, o⟩)
      rw [map_mul, map_mul, aux_sym_3, e] at b
      rw [← aux_eq_lem_12289, ← aux_eq_lem_12289]
      exact (congrArg (fun X => AuxNs133 _ (aux_decl_38 X)) b).mpr (aux_lem_15355 _)
    have := Fact.mk hp
    have := aux_sym_6144 (v := v) hp
    let ι := ZMod.castHom (dvd_refl p) (ResidueField v.V)
    let a₀ := fun τ => (⟨_, am a a' τ⟩ : v.V)
    let E₀ : aux_sym_5046 D.n v.V := of fun x y => ⟨_, a x y⟩
    let E₁ : aux_sym_5046 D.n v.V := of fun x y => ⟨_, a' x y⟩
    have inj := Matrix.map_injective (m := Fin D.n) (n := Fin D.n) (f := v.V.subtype) Subtype.val_injective
    have i₀ : E₁ * E₀ = 1 := inj (Matrix.map_mul.trans (i.trans (Matrix.map_one _ rfl rfl).symm))
    have e₀ : ρ.ω.map Int.cast = E₀ * diagonal (fun j => a₀ (t j).1) * E₁ := inj (h_step_10740.trans (by
      simp only [Matrix.map_mul, diagonal_map (map_zero _)]; rfl))
    have aux_sym_5284 : ∀ (R : Type) [CommRing R], (aux_sym_9261 D.L R).det = (aux_sym_9261 D.L ℤ).det := fun R _ => (Int.cast_det _).symm
    obtain ⟨W, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := finrank_submodule_eq_zero_of_det_lem ι (ω := ρ.ω.map Int.cast) (E := E₀.map (residue _)) (E' := E₁.map (residue _))
      (a := fun j => residue _ (a₀ (t j).1)) (residue _ (a₀ σ)) (by rw [← Matrix.map_mul, i₀, Matrix.map_one _ (map_zero _) (map_one _)])
      (by rw [← diagonal_map (map_zero _), ← Matrix.map_mul, ← Matrix.map_mul, ← e₀]; ext; simp)
      ((Fintype.card_le_of_injective (fun j => (t j.1).2) fun x y e => by
        have s : ∀ x : {j // residue _ (a₀ (t j).1) = residue _ (a₀ σ)}, (t x.1).1 = σ := fun x => by_contra fun n =>
          nu (sub_ne_zero.2 (ρ.aux_sym_5619.1.ne n)) (u _ _) ((aux_lem_21176 (a₀ _ - a₀ σ)).1 (by rw [map_sub, x.2, sub_self]))
        exact Subtype.ext (t.injective (Prod.ext ((s x).trans (s y).symm) e))).trans_eq (Fintype.card_fin 3))
      (aux_eq_lem_11208 ρ _) (fun z => nu (det_ne_zero_lem_7 D.mem) k (by
        obtain ⟨m, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ((aux_sym_5284 _).symm.trans z)
        rw [aux_sym_5284, e, Int.cast_mul, Int.cast_natCast]; exact aux_sym_10448 (intCast_mem _ m) l))
    obtain ⟨ln, S, s1, s2⟩ := aux_sym_10146 _ p _ W (by omega) aux_eq_lem_13520 aux_sym_3055 aux_sym_2416
    have p0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have aux_sym_5119 : ∀ {B B' : aux_sym_5046 D.n ℤ} {β β'}, aux_sym_3395 B = (p : ℚ) • β → aux_sym_3395 B' = (p : ℚ) • β' → aux_sym_3395 (Bᵀ * aux_sym_9261 D.L ℤ * B') = (p ^ 2 : ℚ) • (βᵀ * aux_sym_9261 D.L ℚ * β') :=
      fun {B B' β β'} e e' => by
        rw [aux_eq_lem_7136, aux_eq_lem_7136, show aux_sym_3395 Bᵀ = (aux_sym_3395 B)ᵀ from rfl, e, e', transpose_smul, smul_mul_assoc, smul_mul_smul_comm, pow_two]; rfl
    let AuxStruct245 := fun β s => μ β ∈ ρ.H v.V p M σ ∧ ∃ B, aux_sym_3395 B = (p : ℚ) • μ β ∧ aux_sym_2711 (p ^ 2) (Bᵀ * aux_sym_9261 D.L ℤ * B) 0 ∧
      ∃ u : aux_sym_3583 D.n (ZMod p), u ≠ 0 ∧ B.map Int.cast = vecMulVec s u
    have A : ∀ β, μ β ∈ ρ.H v.V p M σ → ∃ s ∈ S, AuxStruct245 β s := fun β h => by
      obtain ⟨b, -, -, e, n⟩ := aux_sym_10874.1 h
      obtain ⟨-, aux_sym_8407, aux_sym_6691, -, ⟨B, eB⟩, -⟩ := aux_iff_lem_2089.1 b
      have o : Bᵀ * aux_sym_9261 D.L ℤ * B = (p : ℤ) ^ 2 • aux_sym_9261 D.L ℤ := aux_lem_3805 (by rw [aux_sym_5119 eB eB, L.aux_sym_10576.aux_sym_9261 aux_sym_6691.1 aux_sym_8407, aux_sym_7850]; push_cast; rfl)
      let x := fun j i => (B i j : ZMod p)
      have x0 : ∀ j j', x j ⬝ᵥ aux_sym_9261 D.L (ZMod p) *ᵥ x j' = 0 := fun j j' => by
        simpa [mul_apply, mulVec, dotProduct, aux_sym_9261, x, -zsmul_eq_mul] using congrArg (Int.cast : ℤ → ZMod p) (congrFun₂ ((mul_assoc Bᵀ _ B).symm.trans o :) j j')
      have aux_sym_2158 : B.map Int.cast = (p : ℂ) • aux_decl_38 (μ β) := (aux_sym_6386 B).symm.trans (eB ▸ Matrix.ext fun _ _ => by simp)
      have aux_sym_5634 : ∀ j, x j ∈ W := fun j => aux_sym_9490 _ (funext fun y => by
        have := (aux_lem_21176 ((((ρ.ω * B) y j : ℤ) : v.V) - a₀ σ * ((B y j : ℤ) : v.V))).2 (Eq.trans_lt (congrArg _ (by
          have : (ρ.ω.map Int.cast * B.map Int.cast - ρ.a σ • B.map Int.cast : aux_sym_5046 D.n ℂ) =
              (p : ℂ) • ((ρ.ω.map Int.cast - ρ.a σ • 1) * aux_decl_38 (μ β) : aux_sym_5046 D.n ℂ) := by
            rw [← mul_smul_comm, ← aux_sym_2158, sub_mul, smul_mul_assoc, one_mul]
          simpa [mul_apply, a₀] using congrFun₂ this y j)) (aux_sym_10448 (e y j) l))
        simpa [mul_apply, mulVec, dotProduct, x, sub_eq_zero] using this)
      obtain ⟨j, x1⟩ : ∃ j, x j ≠ 0 := by_contra fun z => n fun y j => by
        obtain ⟨m, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (congrFun (not_not.1 (not_exists.1 z j)) y)
        rw [← mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero) (show (p : ℂ) * m = p * aux_decl_38 (μ β) y j by simpa [e] using congrFun₂ aux_sym_2158 y j)]
        exact intCast_mem _ _
      obtain ⟨s, m, c, e⟩ := s2 _ (aux_sym_5634 j) (x0 j j) x1
      choose c' e' using fun j' => ln _ (aux_sym_5634 j) _ (aux_sym_5634 j') x1 (x0 j j) (x0 j j') (x0 j' j')
      have z : ∀ j' y, x j' y = s y * (c' j' * c) := fun j' y => by rw [e' j', e]; simp only [Pi.smul_apply, smul_eq_mul]; ring
      exact ⟨s, m, h, B, eB, fun y y' => ⟨aux_sym_9261 D.L ℤ y y', by simp [o, -zsmul_eq_mul]⟩, fun j => c' j * c,
        fun q => x1 (funext fun y => by rw [z, show c' j * c = 0 from congrFun q j, mul_zero]; rfl), Matrix.ext fun y j' => z j' y⟩
    have B : ∀ β β' s, AuxStruct245 β s → AuxStruct245 β' s → AuxNs133 v.V.toSubring (aux_decl_38 ((μ β)⁻¹ * μ β')) := by
      rintro β β' s ⟨h, B, e, b⟩ ⟨-, B', e', b'⟩
      choose Z z using aux_sym_3546 _ p _ B B' s hp (by omega) aux_eq_lem_13520 (by rintro _ (rfl | rfl); exacts [b, b'])
      have o : aux_sym_3395 (of Z) = (μ β)ᵀ * aux_sym_9261 D.L ℚ * μ β' := Matrix.ext fun x y => mul_left_cancel₀ (pow_ne_zero 2 p0) (by
        simpa using (congrArg (Int.cast : ℤ → ℚ) ((z x y).symm.trans (sub_zero _))).trans (congrFun₂ (aux_sym_5119 e e') x y))
      refine aux_sym_5653 k ?_
      have := aux_lem_15355 (S := v.V.toSubring) (of Z)
      rwa [o, aux_eq_lem_12289, aux_eq_lem_12289, show aux_decl_38 (aux_sym_9261 D.L ℚ) = aux_sym_9261 D.L ℂ from Matrix.ext fun _ _ => Rat.cast_intCast _,
        show aux_decl_38 (μ β)ᵀ = (aux_decl_38 (μ β))ᵀ from rfl, ← aux_eq_lem_1869 h.1, mul_assoc, ← aux_eq_lem_12289] at this
    choose! y hy using fun s (h : ∃ β, AuxStruct245 β s) => h
    refine ⟨S.image y, Finset.card_image_le.trans s1, fun β h => ?_⟩
    obtain ⟨s, m, c⟩ := A β h
    have c' := hy s ⟨β, c⟩
    obtain ⟨γ, b, e⟩ := aux_lem_24660 hp (Nat.coprime_of_lt_prime M0.ne' aux_sym_7269 hp).symm (j := 1) (j' := 1) ((pow_one p).symm ▸ c'.1.1)
      ((pow_one p).symm ▸ h.1) (aux_lem_4045 c'.1.2.1 (aux_lem_5075 h.2.1)) (B _ _ s c' c) (B _ _ s c c')
    exact ⟨_, Finset.mem_image_of_mem y m, (g _).2 ⟨γ, b, by rw [map_mul, aux_sym_3, e, ← mul_assoc, aux_eq_lem_14076 c'.1.1, one_mul]⟩⟩
  obtain rfl := inv_eq_right_inv e
  choose x hx using aux_sym_5908.complex_eq_lem_225 ρ.wt (aux_lem_11211 hk) fun τ => (Submodule.span_le (p := LinearMap.eqLocus (aux_decl_38 δ).mulVecLin .id)).2 (by
    rintro _ ⟨a, m, rfl⟩
    exact (aux_eq_lem_2452 δ _).symm.trans (congrArg aux_sym_135 ((eq_of_matrix_lem_481 δ a).trans (congrArg aux_sym_8218 (f a m))))) (ρ.tor τ)
  have h_step_18751 := dg _ _ hx
  have aux_sym_10462 : ∀ j, v.V.valuation (x j) = v.V.valuation p ^ (if σ = j.1 then 1 - (j.2.1 : ℤ) else 0) := fun j =>
    w _ _ _ (ρ.e.ne_zero j) ((ρ.wt σ j).trans (by split_ifs <;> simp)) (hx j)
  obtain ⟨c1, c2, -⟩ := conj i (w := fun j => if σ = (t j).1 then 1 - ((t j).2.1 : ℤ) else 0) (fun j => by
    have := (t j).2.2
    split_ifs <;> omega) rfl hp a a' hk h_step_18751 fun j => aux_sym_10462 _
  obtain ⟨-, h1, h2, h3, -⟩ := aux_iff_lem_2089.1 hk
  have q' := aux_lem_10507 (show Eqv p (M * d * d) δ 1 by rwa [mul_assoc, ← pow_two]) (aux_iff_lem_2089.1 h).2.2.2.2.1.choose_spec (aux_iff_lem_2089.1 h).2.2.2.2.2.choose_spec
  rw [mul_one, e] at q'
  have r := (of_prime_coprime_lem_5 (v := v) hp co h).le aux_le_lem_4959
  have r' := (of_prime_coprime_lem_5 (v := v) hp co (aux_lem_33225 h)).le aux_le_lem_4959
  refine aux_sym_10874.2 ⟨of_prime_coprime_lem_4 hp v co h (aux_lem_33225 h) (aux_iff_lem_2089.2 ⟨hp.pos, h1, h2, h3, aux_lem_2171 hp hk c1, aux_lem_2171 hp (aux_lem_33225 hk) c2⟩) (aux_sym_1308.symm ▸ q'), q',
    (c.mul_left ?_).mul_left (aux_lem_7938 h c), ?_, fun m => ?_⟩
  · refine Matrix.map_injective (f := (Rat.cast : ℚ → ℂ)) Rat.cast_injective ((aux_eq_lem_12289 ..).trans (Eq.trans ?_ (aux_eq_lem_12289 ..).symm))
    exact aux_sym_5908.aux_eq_lem_4159 ρ.e fun j => by simp only [aux_sym_6386, ← mulVec_mulVec, ρ.aux_sym_5619.2.2, hx, mulVec_smul, smul_smul, mul_comm]
  · rw [aux_eq_lem_12289, aux_eq_lem_12289, ← mul_assoc, ← mul_assoc, aux_eq_lem_5048 c, mul_assoc (aux_decl_38 η), dg (_ * aux_decl_38 δ) (fun j => x j * (ρ.a j.1 - ρ.a σ)) fun j => by
      simp only [← mulVec_mulVec, hx, mulVec_smul, sub_mulVec, ρ.aux_sym_5619.2.2, smul_mulVec, one_mulVec, ← sub_smul, smul_smul]]
    refine (r.mul ((of_subring_lem_23 i a a').2 fun j => ?_)).mul r'
    by_cases o : σ = (t j).1
    · simp [o]
    · exact mul_mem (aux_mem_lem_1664 (by simp [aux_sym_10462, o])) (sub_mem (am a a' _) (am a a' _))
  · have := (r'.mul m).mul r
    rw [← aux_eq_lem_12289, ← aux_eq_lem_12289, mul_assoc, mul_assoc, aux_eq_lem_14076 h, mul_one, ← mul_assoc, aux_eq_lem_14076 h, one_mul, h_step_18751, of_subring_lem_23 i a a'] at this
    refine nu (Nat.cast_ne_zero.2 hp.ne_zero) (aux_mem_lem_1664 ?_) l
    simpa [aux_sym_10462] using aux_sym_4613 (this (t.symm (σ, 2)))

end aux_sym_6671.aux_sym_9823.aux_sym_10149
