import Proofs.CoreArithmetic.CoreArithmeticNs2466DetEq66
set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.CoreArithmeticNs2466
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.K CoreArithmeticNs1734.A CoreArithmeticNs1734.CoreArithmeticNs2402 PolynomialRingsNs280 MvPolynomial
open Lie (MatrixLinearNs34)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk)
section
variable {p m : ℕ} {R O W : Type} [CommRing R] [CommRing O] [CommRing W] {U : SchemesCurvesNs794 p W m}
theorem ideal_exists_lem_86 (h : MatrixLinearNs1720 p O) (q : (polynomial_rings_eq_lem_4420 p O).IsMaximal) {a : O} (n : a ≠ 0) : ∃ c, a ∣ (p : O) ^ c := by
  obtain ⟨i, hi⟩ := not_forall.1 (mt (witt_subspace_eq_zero_lem_8 h) n)
  clear n
  induction i generalizing a with
  | zero => exact absurd (by simp) hi
  | succ i ih =>
    by_cases k : (p : O) ∣ a
    · obtain ⟨b, rfl⟩ := k
      exact (ih fun u => hi (pow_succ' (p : O) i ▸ mul_dvd_mul_left _ u)).elim fun c u => ⟨c + 1, pow_succ' (p : O) c ▸ mul_dvd_mul_left _ u⟩
    · exact ⟨0, (schemes_curves_eq_lem_502 h q k).dvd⟩
variable (w : SchemesCurvesNs410 p W)
include w
theorem schemes_curves_eq_of_ideal_prime_lem_16 (sum_eq_lem_1098 : IsMvpolyPolyDetExistsPred6) (un : IsPolyValExistsPred2) {φ} (o : SchemesCurvesNs752 p φ φ (RingHom.id O)) (z : U.S →+* O) {ι : Type} (V : ι → SchemesCurvesNs794 p W m)
    (π : ∀ i, U.S →+* (V i).S) (h : ∀ i, MatrixLinearNs2814 U (V i) (π i) ∧ ∃ Q : Ideal (V i).S, Q.IsPrime ∧ Q.comap (π i) = (polynomial_rings_eq_lem_4420 p O).comap z) (s : Finset ι) :
    ∃ (T : Type) (_ : CommRing T) (ψ : T →+* T) (j : O →+* T), SchemesCurvesNs752 p φ ψ j ∧ ∀ i ∈ s, ∃ y : (V i).S →+* T, y.comp (π i) = j.comp z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨O, _, φ, _, o, by simp⟩
  | insert i s _ ih =>
    obtain ⟨T, _, ψ, j, a, b⟩ := ih
    obtain ⟨c, Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := h i
    obtain ⟨T', _, χ, k, y, d, f, -⟩ := un.1 p _ _ T (π i) w.1 (V i).pad ((sum_eq_lem_1098 p W m U w).1 _ _ c) ψ (j.comp z) Q a.self witt_subspace_eq_lem_336 (core_arithmetic_exists_lem_182.trans
      (le_antisymm (fun _ u => PureShimura.SchemesCurvesNs588.matrix_linear_le_lem j u) fun r u => mem_span_singleton.2 (o.IsAbsExistsPred10 a _ (mem_span_singleton.1 u))))
    exact ⟨T', _, χ, _, a.comp d, (Finset.forall_mem_insert _ _ _).2 ⟨⟨y, f⟩, fun l u => (b l u).elim fun v e =>
      ⟨k.comp v, by rw [RingHom.comp_assoc, e, RingHom.comp_assoc]⟩⟩⟩
theorem zmod_exists_lem_22 (tensor_liouville_eq_lem : SumStruct6) (cl : IsAbsEventuallyPred4) {t : Fin m → R}
    (measurableDef_2 : ∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ polynomial_rings_eq_lem_4420 p R, f.Etale ∧ ∀ i, f (X i) = mk _ (t i))
    (un : ∀ x x' : R →+* W, TensorLiouvilleNs16 (polynomial_rings_eq_lem_4420 p W) x x' → (∀ i, x' (t i) = x (t i)) → x' = x) {x : R →+* U.S} (k : ∀ i, x (t i) = U.t i) {κ : Type}
    (y : U.S →+* O) (pa : MatrixLinearNs1720 p O) (q : (polynomial_rings_eq_lem_4420 p O).IsMaximal) (v : κ → O) (𝒪 : (R →+* W) → (κ → W) → Prop) (i : ℕ)
    (h : ∀ f : MvPolynomial (R ⊕ κ) W, (∀ ξ o, 𝒪 ξ o → (p : W) ^ i ∣ eval (Sum.elim ξ o) f) →
      (p : O) ^ i ∣ f.eval₂ (y.comp U.j) (Sum.elim (y.comp x) v)) (F : MvPolynomial κ U.S)
    (hF : ∀ z ∈ U.CoreArithmeticStepNs2, ∀ o, 𝒪 (z.comp x) o → (p : W) ^ i ∣ F.eval₂ z o) : (p : O) ^ i ∣ F.eval₂ y v := by
  obtain ⟨f, f1, f2⟩ := measurableDef_2
  obtain ⟨n, a, b, e1, e2⟩ := tensor_liouville_eq_lem _ _ f f1
  obtain ⟨a, rfl⟩ := (Ideal.Quotient.mk_surjective (I := polynomial_rings_eq_lem_4420 p R)).comp_left a
  obtain ⟨b, rfl⟩ := (Ideal.Quotient.mk_surjective (I := polynomial_rings_eq_lem_4420 p R)).comp_left b
  have ev : ∀ {A : Type} [CommRing A] (z : U.S →+* A) (ξ : R →+* A) o, ((∑ l, C (x (a l)) * X (.inl (b l))) ^ i * rename Sum.inr F).eval₂ z
      (Sum.elim ξ o) = (∑ l, z (x (a l)) * ξ (b l)) ^ i * F.eval₂ z o := fun z ξ o => by
    simp [eval₂_mul, eval₂_pow, eval₂_sum, eval₂_rename]
  have := cl p W m U w (R ⊕ κ) O y (Sum.elim (y.comp x) v) {o | ∃ ξ o', 𝒪 ξ o' ∧ o = (ξ ∘ t, Sum.elim ξ o')} i q (fun g u => by
    have := h (rename (Sum.elim (Sum.inl ∘ t) id) g) fun ξ o r => by
      rw [eval_rename, show Sum.elim ξ o ∘ Sum.elim (Sum.inl ∘ t) id = Sum.elim (ξ ∘ t) (Sum.elim ξ o) from funext (by rintro (_ | _) <;> rfl)]
      exact u (ξ ∘ t, Sum.elim ξ o) ⟨ξ, o, r, rfl⟩
    rwa [eval₂_rename, show Sum.elim (y.comp x) v ∘ Sum.elim (Sum.inl ∘ t) id = Sum.elim (y ∘ U.t) (Sum.elim (y.comp x) v) from
      funext (by rintro (l | _); exacts [congrArg y (k l), rfl])] at this)
    ((∑ l, C (x (a l)) * X (.inl (b l))) ^ i * rename Sum.inr F) (by
      rintro _ ⟨ξ, o, r, rfl⟩ z s c
      have c : ∀ l, z (x (t l)) = ξ (t l) := fun l => (congrArg z (k l)).trans (congrFun c l)
      rw [ev]
      by_cases d : (p : W) ∣ ∑ l, z (x (a l)) * ξ (b l)
      · exact (pow_dvd_pow_of_dvd d i).mul_right _
      obtain rfl := un ξ (z.comp x) (fun g => (w.2.2.1.isPrime.mem_or_mem (Ideal.Quotient.eq_zero_iff_mem.1 (by
        simpa using e2 _ (injDef_100 (z.comp x)) (injDef_100 ξ) (ringHom_ext' (Subsingleton.elim _ _) fun l => by simp [f2, c]) (mk _ g)))).resolve_left
          fun u => d (mem_span_singleton.1 u)) c
      exact (hF z s o r).mul_left _)
  rw [ev] at this
  exact ((schemes_curves_eq_lem_1380 pa.2 isUnit_one (by simpa using schemes_curves_dvd_lem_12 (y.comp x) (tensor_liouville_iff_lem_72.1 (by simpa using e1 : mk _ (∑ l, a l * b l) = mk _ 1)))).pow
    i).dvd_mul_left.1 this
end

variable {p : ℕ} {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {N M : ℕ} {O : Type} [CommRing O] {a a' : CoreArithmeticNs3552 e (3 * M)}
  {κ : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)}
theorem schemes_curves_dvd_of_coprime_lem {E₀} (r : ArtinGaloisNs2632 e E₀) (c : M.Coprime p) (m : a ∈ e.𝒜 _) (m' : a' ∈ e.𝒜 _) {j : e.W →+* O} {x x' Γ} (h : ArtinGaloisNs2456 e N a a' κ j x x' Γ)
    (i : ℕ) (f) (k : ∀ ξ val_fld_48 Γ', IsCoreArithmeticExistsPred412 N a' κ ξ val_fld_48 Γ' → (p : e.W) ^ i ∣ val e a a' (.id _) ξ val_fld_48 Γ' f) : (p : O) ^ i ∣ val e a a' j x x' Γ f :=
  h i f fun α y _ _ _ o t => by
    obtain ⟨-, ξ, val_fld_48, _, _, _, _, -, rfl, rfl, -, rfl, -⟩ := IsMatrixLinearMemPred30 r c m m' o t
    have := computable_dvd_lem_2 e.ι (k ξ val_fld_48 _ ⟨α, y, o, t⟩)
    rwa [artin_galois_eq_lem_8756, RingHom.comp_id] at this
theorem schemes_curves_mem_lem_184 {ξ val_fld_48 Γ} (h : IsCoreArithmeticExistsPred412 N a' κ ξ val_fld_48 Γ) : ArtinGaloisNs2456 e N a a' κ (.id _) ξ val_fld_48 Γ := fun i f k => h.elim fun α h => h.elim fun y h =>
  schemes_curves_dvd_lem_10 _ (by rw [artin_galois_eq_lem_8756, map_pow, map_natCast]; exact k α y _ _ _ h.1 h.2)
theorem ideal_eq_lem_138 (w : IsNcardAbsExistsPred22) (m : a ∈ e.𝒜 _) (x x' : a.R →+* e.W) (h : TensorLiouvilleNs16 (polynomial_rings_eq_lem_4420 p e.W) x x') (k : ∀ i, x' (a.t i) = x (a.t i)) : x' = x :=
  (CoreArithmeticNs3984.witt_subspace_exists_lem_64 e m).elim fun _ l => ((CoreArithmeticNs3984.witt_subspace_eq_lem_834 e m l).measurableDef_2 _ _ (core_arithmetic_eq_lem_20546 w e.toLoc).2.1.2 (Ideal.mem_span_singleton_self _) x _
    fun i => CoreArithmeticNs3984.witt_subspace_eq_lem_886 x (a.t i)).unique ⟨h, k⟩ ⟨CoreArithmeticNs3984.witt_subspace_eq_lem_886 x, fun _ => rfl⟩
def IsSchemesCurvesMemPred : Prop := IsPrimePrimeExistsPred fun {_ _ p _} e _ => IsPrimePrimeLtPred e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ (O : Type) [CommRing O] (j : e.W →+* O) x x' Γ, MatrixLinearNs1720 p O →
  (polynomial_rings_eq_lem_4420 p O).IsMaximal → ArtinGaloisNs2456 e N a a' κ j x x' Γ → CoreArithmeticInjNs2 e a' j x'
theorem abs_lt_lem_214 (w : IsNcardAbsExistsPred22) (tensor_liouville_eq_lem : SumStruct6) (cl : IsAbsEventuallyPred4) (complexAnalyticDef_134 : IsMatrixPrimeNormExistsPred4) (sum_eq_lem_1098 : IsAbsSumLePred38) (nb : ConvexMeasureNs918) (IsMvpolyPolyCoeffNeZeroPred : IsLogSumNeZeroPred6) : IsSchemesCurvesMemPred := schemes_curves_eq_lem_2998 nb <| schemes_curves_eq_lem_2998 IsMvpolyPolyCoeffNeZeroPred <|
    abelianHeightsDef_230 fun D _ p _ e _ h3 _ ⟨E₀, IsMvpolyPolyCoeffNeZeroPred⟩ _ nb M c a m a' m' N κ O _ j x x' Γ pa q h => by
  have core_arithmetic_eq_lem_20546 := core_arithmetic_eq_lem_20546 w e.toLoc
  obtain ⟨B, _, i, y, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := complexAnalyticDef_134 p _ a'.R (MvPolynomial (Fin e.s.m) e.W) _ combinatorics_graph_prop_lem_2 ⟨a'.matrix_linear_eq_zero_of_norm_lem_2, a'.tendsto_eq_lem_400⟩ (schemes_curves_eq_lem_1186 a'.measurableDef_2)
    (MvPolynomial.map (Int.castRingHom _)) (IsRegular.of_ne_zero fun z => core_arithmetic_eq_lem_20546.2.1.1.ne_zero (C_eq_zero.1 ((map_natCast C p).trans z)))
  let U : mvpolyPolySuppDef_14 e := ⟨B, i.comp C, fun l => i (X l), mvpoly_poly_eq_lem_1986, by
    rwa [show eval₂Hom (i.comp C) (fun l => i (X l)) = i from ringHom_ext (by simp) (by simp)]⟩
  obtain ⟨z, ⟨matrix_linear_mem_lem_1776, rfl⟩, -⟩ := polynomial_rings_exists_lem_690 O (eval₂Hom j fun l => x' (a'.t l)) x' pa.2 (ringHom_ext' (Subsingleton.elim _ _) (by simp))
  obtain rfl : z.comp U.j = j := RingHom.ext fun r => (DFunLike.congr_fun matrix_linear_mem_lem_1776 _).trans (eval₂Hom_C _ _ r)
  obtain ⟨s, ε, V, π, c1, c2⟩ := schemes_curves_eq_lem_1604 core_arithmetic_eq_lem_20546 sum_eq_lem_1098 U
  obtain ⟨l, u⟩ := c1 O z pa q
  by_contra n
  refine q.ne_top (Ideal.eq_top_of_isUnit_mem _ (mem_span_singleton.2 ?_) u)
  simpa using zmod_exists_lem_22 core_arithmetic_eq_lem_20546 tensor_liouville_eq_lem cl a'.measurableDef_2 (ideal_eq_lem_138 w m') (U := U) (x := y) (fun l => by simpa using DFunLike.congr_fun polynomial_rings_eq_lem_3516 (X l)) z pa q Empty.elim
    (fun val_fld_48 _ => ∃ ξ Γ', IsCoreArithmeticExistsPred412 (a := a) N a' κ ξ val_fld_48 Γ') 1 (fun f k => by
      have := schemes_curves_dvd_of_coprime_lem IsMvpolyPolyCoeffNeZeroPred c m m' h 1 (rename (Sum.elim (.inr ∘ .inl) Empty.elim) f) fun ξ val_fld_48 Γ' o => by
        rw [val, eval₂_rename, Sum.comp_elim]; exact k val_fld_48 _ ⟨ξ, Γ', o⟩
      rwa [val, eval₂_rename, Sum.comp_elim, Subsingleton.elim (_ ∘ Empty.elim) Empty.elim] at this) (C (ε l)) fun v v0 _ ⟨_, _, _, _, _, t⟩ => by
      rw [eval₂_C, pow_one]
      by_contra d
      obtain ⟨v', rfl⟩ := (c2 l).2.2 _ v core_arithmetic_eq_lem_20546.2.1.2 (schemes_curves_eq_lem_502 core_arithmetic_eq_lem_20546.2.1 core_arithmetic_eq_lem_20546.2.2.1 d)
      obtain ⟨z', rfl⟩ := (c2 l).2.2 _ z pa.2 u
      obtain ⟨-, -, E, E', -, o, -⟩ := t
      refine n ⟨_, _, _, o, fun r k => (((nb M c a' m').1 r k).2 _ (V l).j ((π l).comp y) (V l).pad (c2 l).2.1).imp fun g hg => ⟨?_, ?_⟩⟩
      · exact congrArg e.ι ((DFunLike.congr_fun (((c2 l).1.combinatoricsGraphDef_306 v').symm.trans v0) g).symm.trans (congrArg v' hg))
      · exact (congrArg z' hg).symm.trans (DFunLike.congr_fun ((c2 l).1.combinatoricsGraphDef_306 z') g).symm
def ArtinGaloisNs46 : Prop := IsPrimePrimeExistsPred fun {D _ p _} e _ => IsPrimePrimeLtPred e fun {L} a => ∀ a₁ ∈ e.𝒜 L, ∀ a₂ ∈ e.𝒜 L, ∀ N, ∀ κ₁ ∈ matrix_linear_exists_lem_1216 D p 3, ∀ κ₂ ∈ matrix_linear_exists_lem_1216 D p 3,
  ∀ (U : mvpolyPolySuppDef_14 e) x x₂ Γ, CoreArithmeticNs1898 a N a₂ κ₂ U x x₂ Γ → ∀ z ∈ U.CoreArithmeticStepNs2, ∀ x₁ Γ₁ g, IsUnit g → Γ.map z = g * Γ₁ → IsCoreArithmeticExistsPred412 N a₁ κ₁ (z.comp x) x₁ Γ₁ →
    ArtinGaloisNs2456 e 0 a₁ a₂ (κ₂ * κ₁⁻¹) (.id _) x₁ (z.comp x₂) g
theorem idealDef_4 (polynomial_rings_iff_lem_218 : IsMatrixLinearExistsPred380) (on : IsMatrixLinearNeZeroPred4) : ArtinGaloisNs46 := schemes_curves_eq_lem_2998 polynomial_rings_iff_lem_218 <| schemes_curves_eq_lem_2998 on <|
    abelianHeightsDef_230 fun D C p _ e _ h3 _ on _ polynomial_rings_iff_lem_218 M matrixDef_390 a m a₁ m₁ a₂ m₂ N κ₁ k₁ κ₂ k₂ U x x₂ Γ F₂ z s x₁ Γ₁ g u eg ⟨α, y, o, t⟩ => by
  obtain ⟨α₂, y₂, -, t₂⟩ := (polynomial_rings_iff_lem_218 M matrixDef_390 a m a₂ m₂ N κ₂ U x x₂ _ F₂).2.2.2.2.1 _ (abs_exists_lem_388 s)
  obtain ⟨d, β, β', τ, h, cd, hb, hb', rfl, matrix_linear_le_lem_2040, -, -, -, core_arithmetic_le_lem_1704⟩ := id o
  obtain ⟨t1, t2, E, E₁, v, v₁, w₁⟩ := id t
  obtain ⟨γ₀, -, t₂⟩ := core_arithmetic_exists_lem_926 (fun _ => core_arithmetic_mem_lem_518 k₂) t₂ v
  obtain ⟨-, s2, E', E₂, v', v₂, w₂⟩ := id t₂
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  rw [matrix_linear_eq_lem_11686 h3 l v' v, RingHom.coe_comp, ← Matrix.map_map, eg, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, ← w₁, Matrix.mul_smul,
    ← Matrix.mul_assoc] at w₂
  replace w₂ := smul_right_injective _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))) w₂
  obtain ⟨γ, k, q⟩ := (on N β ⟨d, cd, hb⟩).2 _ _ ((on N β ⟨d, cd, hb⟩).1 α o t1 (core_arithmetic_lt_lem_362 l k₁ t))
    ⟨core_arithmetic_lt_lem_362 l k₂ t₂, M, matrixDef_390, a, m, a₂, m₂, U, x, x₂, _, F₂.polynomial_rings_eq_lem_78 (matrix_eq_lem_450 s2), z, s, core_arithmetic_eq_lem_17738 (matrix_eq_lem_450 s2) t₂⟩
    M matrixDef_390 a₁ m₁ M matrixDef_390 a₂ m₂ _ _ E₁ E₂ _ v₁ v₂ (u.map e.ι.mapMatrix) w₂
  rw [q] at s2 v₂ w₂
  rw [core_arithmetic_eq_lem_9512, schemes_curves_eq_lem_658 matrix_linear_le_lem_2040 core_arithmetic_le_lem_1704] at v₂
  refine schemes_curves_mem_lem_184 ⟨submoduleDef_162 γ, _, polynomial_rings_exists_lem_350 cd hb' k, matrix_linear_mem_lem_924 k, ?_, E₁, E₂, schemes_curves_eq_lem_658 matrix_linear_le_lem_2040 core_arithmetic_le_lem_1704 ▸ v₁, v₂, ?_⟩
  · have := matrix_linear_eq_lem_278 (core_arithmetic_iff_lem_468.1 k₁.2.2) (core_arithmetic_dvd_lem_168 (matrix_linear_eq_lem_10978 (fun _ => core_arithmetic_mem_lem_976 γ) (matrix_eq_lem_450 t2)) (matrix_eq_lem_1392 (p := p) (submoduleDef_162 γ) α ▸ s2))
    rwa [mul_assoc, core_arithmetic_mem_lem_406 h3 k₁.1, mul_one] at this
  · have := congrArg (fun x : ArtinGaloisNs1316 e => x * coeff_deg_sum_mem_lem α⁻¹) w₂
    simp only [matrix_eq_lem_2252, Matrix.mul_assoc, matrix_linear_eq_lem_3484 t1, Matrix.mul_one] at this
    exact (one_smul _ _).trans this

end PureShimura.ArtinGaloisNs1838.CoreArithmeticNs2466
