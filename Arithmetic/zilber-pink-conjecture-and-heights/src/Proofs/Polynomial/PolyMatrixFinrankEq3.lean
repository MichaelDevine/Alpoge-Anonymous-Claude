import Proofs.Polynomial.PolyMatrixDetEq68
import Proofs.Convex.ConvexMatrixDetEq3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.aux_sym_6270
open Matrix Complex aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10278.A
open W (aux_sym_11009 auxDef_194 aux_sym_4831 aux_sym_1372 aux_sym_816)
open aux_sym_10665 (aux_sym_4497 aux_decl_156 auxDef_10560 aux_sym_364)
open aux_sym_10665.P (aux_sym_4150)
open Z.aux_sym_4567 (aux_lem_27576)

variable {H D : AuxStruct54} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {z : aux_sym_3583 D.n ℝ} {q : ℚ} {l : aux_sym_5046 D.n ℚ} {γ : aux_sym_5527 D.n} {γ' : aux_sym_5527 H.n}
theorem aux_lem_32772 {a b : ℕ} {φ : Matrix (Fin a) (Fin b) ℚ} (r : φ.rank = b) : ∃ ψ : Matrix (Fin b) (Fin a) ℚ, ψ * φ = 1 := by
  obtain ⟨s, e⟩ := φ.mulVecLin.exists_leftInverse_of_injective (Submodule.finrank_eq_zero.1 (by
    have := φ.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fin_fun, show Module.finrank ℚ _ = b from r] at this
    omega))
  exact ⟨LinearMap.toMatrix' s, mulVec_injective (funext fun v => by
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]; exact LinearMap.congr_fun e v)⟩
theorem aux_sym_8633 (D : AuxStruct54) : aux_sym_4062 (aux_sym_9261 D.L ℚ) = aux_sym_9261 D.L ℝ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem aux_sym_6386 {n : ℕ} (γ : aux_sym_5527 n) : aux_sym_4062 (aux_sym_3395 γ) = aux_sym_7426 ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem aux_eq_lem_10805 (γ : aux_sym_5527 D.n) : aux_sym_364 D γ = (aux_sym_7426 ℝ γ).map ofReal := Matrix.ext fun _ _ => (ofReal_intCast _).symm
theorem aux_mem_lem_771 {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) {M : ℕ} (g : γ ∈ D.aux_sym_5807 M) : γ ∈ (aux_sym_10665.P.aux_sym_8370 hy).aux_sym_5807 M :=
  let p := ((aux_lem_8125 D M).1 γ).1 g
  Subgroup.subset_closure ⟨⟨p.1.1, (aux_eq_lem_12938 hy).symm ▸ p.1.2⟩, p.2⟩
theorem aux_lem_16372 (r : φ.rank = H.n) (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (c : ∀ x, ad D.L ℝ z *ᵥ aux_sym_8218 (φ *ᵥ x) = 0)
    (m : ∀ y ∈ H.X, aux_sym_4062 φ *ᵥ y + z ∈ D.X) (k : φᵀ * aux_sym_9261 D.L ℚ * φ = q • aux_sym_9261 H.L ℚ) : aux_sym_9407 H D (aux_sym_4062 φ) z q where
  hom x := by
    induction (aux_lem_29828 : x ∈ _) using Submodule.span_induction with
    | mem x b =>
      obtain ⟨x, -, rfl⟩ := b
      rw [eq_of_matrix_lem_481, aux_eq_lem_11692, aux_eq_lem_11692, ← aux_eq_lem_15563, ← a, aux_eq_lem_15563]
    | zero => simp [aux_eq_zero_lem_1359]
    | add x z _ _ a b => rw [mulVec_add, aux_sym_5935, aux_sym_5935, aux_eq_lem_3490 a b]
    | smul c x _ a => rw [mulVec_smul, aux_sym_8511, aux_sym_8511, aux_eq_lem_2081 c a]
  aux_sym_7755 := Matrix.ext fun i j => by simpa [aux_sym_8218, aux_sym_4062, mul_apply, mulVec, dotProduct, Pi.single_apply] using congrFun (c (Pi.single j 1)) i
  mem := m
  inj := let ⟨ψ, e⟩ := aux_lem_32772 r
    Function.LeftInverse.injective (g := (aux_sym_4062 ψ).mulVec) fun v => by rw [mulVec_mulVec, ← aux_eq_lem_15563, e, aux_eq_lem_4667, one_mulVec]
  aux_sym_9261 := by
    rw [← aux_sym_8633, ← aux_sym_8633, show (aux_sym_4062 φ)ᵀ = aux_sym_4062 φᵀ from rfl, ← aux_eq_lem_15563, ← aux_eq_lem_15563, k]
    exact Matrix.ext fun _ _ => Rat.cast_mul _ _
theorem aux_lem_28567 (s : MatrixStruct4 D l H φ z) (k : φᵀ * aux_sym_9261 D.L ℚ * φ = q • aux_sym_9261 H.L ℚ) : aux_sym_9407 H D (aux_sym_4062 φ) z q :=
  aux_lem_16372 s.hom.2.1 (fun x => (s.hom.2.2 x).1) (fun x => (s.hom.2.2 x).2) (fun y m => (s.aux_sym_4418.subset ⟨y, m, rfl⟩).1) k
theorem aux_sym_3213 (s : MatrixStruct4 D l H φ z) (k : φᵀ * aux_sym_9261 D.L ℚ * φ = q • aux_sym_9261 H.L ℚ) : 0 < q := by
  obtain ⟨q', p, k'⟩ := s.aux_sym_9261
  have : NeZero H.n := ⟨(aux_sym_7990.aux_sym_10535 s.hom.1).ne'⟩
  rwa [smul_left_injective ℚ (fun e => det_ne_zero_lem_7 (R := ℚ) H.mem (by rw [e, det_zero])) (k.symm.trans k')]
theorem aux_decl_44 (aux_sym_9570 : auxDef_4023) (s : auxDef_194 H) (r : φ.rank = H.n) (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (m : γ ∈ D.aux_sym_5807 3)
    (e : aux_sym_3395 γ * φ = φ * aux_sym_3395 γ') (p : ∀ y ∈ H.X, aux_sym_47 γ' y ∈ H.X) : aux_sym_7426 ℝ γ' ∈ aux_sym_11009 H := by
  obtain ⟨ψ, i⟩ := aux_lem_32772 r
  have c : ∀ A B : aux_sym_5046 H.n ℚ, φ * A = φ * B → A = B := fun A B k => by
    rw [← one_mul A, ← i, Matrix.mul_assoc, k, ← Matrix.mul_assoc, i, one_mul]
  obtain ⟨B, hB⟩ := aux_sym_162 m
  refine aux_sym_6386 γ' ▸ aux_sym_9570 H (aux_sym_3395 γ') 1 s ⟨aux_sym_7990.aux_sym_303.2 (.of_mul_eq_one _ (aux_eq_lem_10532 γ').1), rfl, fun x => c _ _ ?_, fun y k => (congrArg (· *ᵥ y)
    (aux_sym_6386 γ')).symm ▸ p y k⟩ (by decide) ?_
  · rw [← aux_lem_7356 e (a x).symm, ← aux_lem_7356 (a _).symm e, ← aux_sym_6373 e]
    exact congrArg (· * φ) (aux_eq_lem_13218 (((aux_lem_8125 D 3).1 γ).1 m).1 _)
  · refine ⟨B.charpoly, B.charpoly_monic, c _ _ ?_⟩
    have k : ∀ P : Polynomial ℤ, Polynomial.aeval (B.map (Int.castRingHom ℚ)) P * φ =
        φ * Polynomial.aeval ((((1 : ℕ) : ℚ) / 3) • (aux_sym_3395 γ' - 1)) P := fun P => by
      induction P using Polynomial.induction_on with
      | C a => rw [Polynomial.aeval_C, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          Matrix.smul_mul, aux_eq_lem_14783, Matrix.mul_smul]
      | add _ _ u v => rw [map_add, map_add, aux_eq_lem_3490 u v]
      | monomial _ _ u =>
        rw [pow_succ, ← mul_assoc, map_mul, map_mul _ (_ * _), Polynomial.aeval_X, Polynomial.aeval_X]
        refine aux_lem_7356 u ((congrArg (· * φ) (Matrix.ext fun i j => ?_)).trans (aux_eq_lem_2081 _ (aux_eq_lem_11273 e aux_eq_lem_14783)))
        simp [aux_sym_3395, hB, one_apply, -zsmul_eq_mul]
    refine (k _).symm.trans ?_
    rw [show B.map _ = (Int.castRingHom ℚ).mapMatrix.toIntAlgHom B from rfl, Polynomial.aeval_algHom_apply, aeval_self_charpoly]
    simp
theorem aux_sym_1011 (s : MatrixStruct4 D l H φ z) (m : γ ∈ D.aux_sym_5807 3) (e : aux_sym_3395 γ * φ = φ * aux_sym_3395 γ') (f : aux_sym_3395 γ * l = l * aux_sym_3395 γ) {y : aux_sym_3583 H.n ℝ} (hy : y ∈ H.X) :
    (aux_sym_7426 ℝ γ * aux_sym_4062 φ = aux_sym_4062 φ * aux_sym_7426 ℝ γ' ∧ aux_sym_7426 ℝ γ *ᵥ z = z) ∧ aux_sym_47 γ' y ∈ H.X := by
  obtain ⟨q, -, k⟩ := s.aux_sym_9261
  have h := aux_lem_28567 s k
  have a := (((aux_lem_8125 D 3).1 γ).1 m).1
  have e' : aux_sym_7426 ℝ γ * aux_sym_4062 φ = aux_sym_4062 φ * aux_sym_7426 ℝ γ' := by rw [← aux_sym_6386, ← aux_sym_6386, ← aux_eq_lem_15563, e, aux_eq_lem_15563]
  have f' : aux_sym_4062 l * aux_sym_7426 ℝ γ = aux_sym_7426 ℝ γ * aux_sym_4062 l := by rw [← aux_sym_6386, ← aux_eq_lem_15563, ← f, aux_eq_lem_15563]
  obtain ⟨x, hx, t⟩ := s.aux_sym_4418.superset (show aux_sym_7426 ℝ γ *ᵥ (aux_sym_4062 φ *ᵥ y + z) ∈ aux_sym_4831 D (aux_sym_1372 l) from ⟨(aux_lem_27576 a).2 _ (h.mem y hy),
    (aux_sym_6373 f' _).trans (congrArg _ (s.aux_sym_4418.subset ⟨y, hy, rfl⟩).2)⟩)
  replace t : aux_sym_4062 φ *ᵥ (x - aux_sym_7426 ℝ γ' *ᵥ y) = aux_sym_7426 ℝ γ *ᵥ z - z := by
    rw [mulVec_sub, ← aux_sym_6373 e', sub_eq_sub_iff_add_eq_add, ← mulVec_add, add_comm z]; exact t
  have u : x - aux_sym_7426 ℝ γ' *ᵥ y = 0 := aux_eq_zero_lem_300 H.mem (aux_sym_4537 fun v => h.inj (by
    rw [← aux_sym_6373 (h.hom _), t, aux_sym_6328, sub_mulVec, mulVec_mulVec v (ad _ _ z), h.aux_sym_7755, ← one_mulVec v, ← (aux_eq_lem_10532 γ').1, ← mulVec_mulVec,
      ← aux_sym_6373 e', aux_sym_6373 (aux_eq_lem_13218 a z).symm, mulVec_mulVec _ (ad _ _ z), h.aux_sym_7755]
    simp))
  rw [u, mulVec_zero] at t
  exact ⟨⟨e', sub_eq_zero.1 t.symm⟩, (sub_eq_zero.1 u ▸ hx :)⟩
theorem up (k : aux_sym_8323) (s : MatrixStruct4 D l H φ z) (i : D.AuxNs199 D l) (aux_sym_5243 : l * l = 1) {f : aux_sym_3583 H.n ℝ → ℂ} (a : H.aux_sym_8435 f) :
    ∃ F, D.aux_sym_8435 F ∧ ∀ y ∈ H.X, f y = F (aux_sym_816 φ y + z) := by
  obtain ⟨q, -, t⟩ := s.aux_sym_9261
  have h := aux_lem_28567 s t
  obtain ⟨ψ, e⟩ := aux_lem_32772 s.hom.2.1
  obtain ⟨F, p, r⟩ := a
  have aux_sym_3129 := s.aux_sym_4418.subset ⟨_, aux_sym_4150, rfl⟩
  have I : Is D.L D.L (aux_sym_4062 l) (aux_sym_4062 l) := ⟨by rw [← aux_eq_lem_15563, aux_sym_5243, aux_eq_lem_4667], aux_eq_lem_6556 i.2.2⟩
  have c : ∀ x, D.co (aux_sym_4062 φ *ᵥ H.y₀ + z) (aux_sym_4062 l *ᵥ x) = (aux_sym_4062 l).map ofReal *ᵥ D.co (aux_sym_4062 φ *ᵥ H.y₀ + z) x := fun x =>
    (congrArg (D.co · _) aux_sym_3129.2).symm.trans (I.co _ x)
  have b : ∀ y ∈ H.X, (aux_sym_4062 ψ).map ofReal *ᵥ D.co (aux_sym_4062 φ *ᵥ H.y₀ + z) (aux_sym_4062 φ *ᵥ y + z) = H.co H.y₀ y := fun y m => by
    rw [h.co aux_sym_4150 m, mulVec_mulVec, ← aux_eq_lem_11993, ← aux_eq_lem_15563, e, aux_eq_lem_4667]; simp
  let T := ((aux_sym_4062 ψ).map ofReal).mulVecLin ∘ₗ ((2 : ℂ)⁻¹ • (LinearMap.id + ((aux_sym_4062 l).map ofReal).mulVecLin))
  refine ⟨_, ((k D _ aux_sym_3129.1).1 _).2 ⟨F ∘ T, p.comp (LinearMap.toContinuousLinearMap T).differentiableOn ?_, fun _ _ => rfl⟩,
    fun y m => (r y m).trans (congrArg F ((b y m).symm.trans (congrArg _ ?_)))⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨w, hw, o⟩ := R.aux_sym_680 aux_sym_3129.1 ⟨x, hx, rfl⟩ ⟨_, i.2.2.2 x hx, c x⟩ (a := 2⁻¹) (b := 2⁻¹) (by norm_num) (by norm_num) (by norm_num)
    replace o : D.co (aux_sym_4062 φ *ᵥ H.y₀ + z) w = (2 : ℂ)⁻¹ • (D.co (aux_sym_4062 φ *ᵥ H.y₀ + z) x + (aux_sym_4062 l).map ofReal *ᵥ D.co (aux_sym_4062 φ *ᵥ H.y₀ + z) x) :=
      o.trans (funext fun i => by simp [mul_add]; rfl)
    obtain ⟨y, m, rfl⟩ := s.aux_sym_4418.superset ⟨hw, R.aux_eq_lem_14891 aux_sym_3129.1 (i.2.2.2 w hw) hw ((c w).trans ((by
      rw [o, mulVec_smul, mulVec_add, mulVec_mulVec, I.aux_sym_4538, one_mulVec, add_comm] : _ = D.co (aux_sym_4062 φ *ᵥ H.y₀ + z) w)))⟩
    exact ⟨y, m, (b y m).symm.trans (congrArg _ o)⟩
  · have := c (aux_sym_4062 φ *ᵥ y + z)
    rw [show aux_sym_4062 l *ᵥ (aux_sym_4062 φ *ᵥ y + z) = aux_sym_4062 φ *ᵥ y + z from (s.aux_sym_4418.subset ⟨y, m, rfl⟩).2] at this
    change _ = (2 : ℂ)⁻¹ • (D.co (aux_sym_4062 φ *ᵥ H.y₀ + z) (aux_sym_4062 φ *ᵥ y + z) + _ *ᵥ D.co (aux_sym_4062 φ *ᵥ H.y₀ + z) (aux_sym_4062 φ *ᵥ y + z))
    rw [← this]; module
theorem aux_sym_4477 (cn : auxDef_10560) (k : aux_sym_8323) (aux_sym_9570 : auxDef_4023) : auxDef_12837 := fun n q => by
  refine ⟨q.den * n.factorial, max 1 q.num.natAbs * n.factorial, by positivity, by positivity, fun D H l φ z aux_sym_9054 _ i aux_sym_5243 s t => ?_⟩
  have h := aux_lem_28567 s t
  have q0 := Rat.num_pos.2 (aux_sym_3213 s t)
  have aux_sym_1303 : (q.den : ℝ) * q = (max 1 q.num.natAbs : ℕ) := by
    rw [max_eq_right (Int.natAbs_pos.2 q0.ne'), Nat.cast_natAbs, abs_of_pos q0]
    exact_mod_cast q.den_mul_eq_num
  obtain ⟨u, u1, aux_sym_8753, aux_sym_10939⟩ := aux_decl_517 h cn k
  refine ⟨fun f => ⟨up k s i aux_sym_5243, fun ⟨F, a, b⟩ => (h.aux_sym_5811 k a).imp fun G c => ⟨c.1, fun y m => (b y m).trans (c.2 y m)⟩⟩,
    u ^ (q.den * n.factorial), pow_mem (S := aux_sym_10665.P.aux_sym_10006 H) u1 _, aux_sym_10665.P.aux_sym_9876 (pow_mem (S := aux_sym_10665.P.aux_sym_10006 H) aux_sym_8753 _)
      fun y _ => (inv_pow _ _).symm, fun y m => ⟨?_, fun γ g γ' e f => ?_⟩⟩
  · rw [pow_mul (aux_decl_156 H y), ← h.aux_sym_8370.aux_decl_156 cn rfl aux_sym_1303 m, ← pow_mul, Pi.pow_apply, norm_pow, pow_right_comm, ← mul_pow, (aux_sym_10939 y m).2.1]
    rfl
  have a := aux_lem_27576 (((aux_lem_8125 D 3).1 γ).1 g).1
  have b := aux_sym_1011 s g e f m
  have c := (aux_sym_10939 y m).2.2 _ (aux_sym_47 γ' y) (Z.aux_sym_4567.aux_lem_24750 a.1) (aux_decl_833 b.1 y ▸ Z.aux_sym_4567.aux_lem_4067 a (h.mem y m))
  have d := aux_sym_6144 (D := aux_sym_10665.P.aux_sym_8370 (h.mem _ aux_sym_4150)) h.aux_sym_8370 cn rfl aux_sym_1303 (aux_mem_lem_771 _ g)
    (aux_decl_44 aux_sym_9570 s.hom.1 s.hom.2.1 (fun x => (s.hom.2.2 x).1) g e fun y m => (aux_sym_1011 s g e f m).2) b.1 aux_sym_9054 m
  rw [aux_eq_lem_10805, aux_eq_lem_10805, Pi.pow_apply, Pi.pow_apply, ← mul_pow]
  exact (congrArg (· ^ _) c).trans ((mul_pow _ _ _).trans (congrArg (· * _) d))
end aux_sym_6671.aux_sym_6529.aux_sym_6270
