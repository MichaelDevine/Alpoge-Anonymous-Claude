import Proofs.Matrix.MatrixDetTrace36
import Proofs.Matrix.MatrixDetLinearMapLe6

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4804
open Matrix aux_sym_6671.L MvPolynomial
variable {D D' : AuxStruct54}

theorem aux_eq_lem_7802 {n n' : ℕ} (x : aux_sym_3583 n ℝ) (x' : aux_sym_3583 n' ℝ) : aux_sym_135 (aux_sym_5035 x x') = aux_sym_5035 (aux_sym_135 x) (aux_sym_135 x') := aux_eq_lem_10637 x x' fun t : ℝ => (t : ℂ)
theorem aux_eq_lem_10558 {n n' : ℕ} (c : ℂ) (x : aux_sym_3583 n ℂ) (x' : aux_sym_3583 n' ℂ) : c • aux_sym_5035 x x' = aux_sym_5035 (c • x) (c • x') := ((linearMapDef_122 ℂ).map_smul c (x, x')).symm
theorem aux_eq_lem_9207 {n n' : ℕ} {A : aux_sym_5046 n ℂ} {B : aux_sym_5046 n' ℂ} (a : A.det ≠ 0) (b : B.det ≠ 0) : (aux_sym_6869 ℂ (A, B))⁻¹ = aux_sym_6869 ℂ (A⁻¹, B⁻¹) :=
  inv_eq_left_inv (by rw [← map_mul, Prod.mk_mul_mk, nonsing_inv_mul _ a.isUnit, nonsing_inv_mul _ b.isUnit]; exact map_one (aux_sym_6869 ℂ))
theorem complex_eq_lem_384 (x : aux_sym_3583 D.n ℝ) (x' : aux_sym_3583 D'.n ℝ) : (aux_sym_2382 D D').aux_sym_905 (aux_sym_5035 x x') = aux_sym_6869 ℂ (D.aux_sym_905 x, D'.aux_sym_905 x') :=
  (congrArg (ad (aux_sym_1102 D.L D'.L) ℂ) (aux_eq_lem_7802 x x')).trans (aux_eq_lem_1883 _ _)
theorem complex_eq_lem_566 (x : aux_sym_3583 D.n ℝ) (x' : aux_sym_3583 D'.n ℝ) : (aux_sym_2382 D D').pm (aux_sym_5035 x x') = aux_sym_6869 ℂ (D.pm x, D'.pm x') := by
  have e : aux_sym_6869 ℂ (D.pm x, D'.pm x') = (2 : ℂ)⁻¹ • (Complex.I • aux_sym_6869 ℂ (D.aux_sym_905 x, D'.aux_sym_905 x') - aux_sym_6869 ℂ (D.aux_sym_905 x, D'.aux_sym_905 x') ^ 2) := by
    rw [← map_pow, ← map_smul, ← map_sub, ← map_smul]; rfl
  rw [e, ← complex_eq_lem_384]; rfl
theorem complex_eq_lem_518 (x : aux_sym_3583 D.n ℝ) (x' : aux_sym_3583 D'.n ℝ) : (aux_sym_2382 D D').aux_sym_68 (aux_sym_5035 x x') = aux_sym_6869 ℂ (D.aux_sym_68 x, D'.aux_sym_68 x') := by
  have e : aux_sym_6869 ℂ (D.aux_sym_68 x, D'.aux_sym_68 x') = -((2 : ℂ)⁻¹ • (Complex.I • aux_sym_6869 ℂ (D.aux_sym_905 x, D'.aux_sym_905 x') + aux_sym_6869 ℂ (D.aux_sym_905 x, D'.aux_sym_905 x') ^ 2)) := by
    rw [← map_pow, ← map_smul, ← map_add, ← map_smul, ← map_neg]; rfl
  rw [e, ← complex_eq_lem_384]; rfl
theorem complex_eq_lem_179 (x : aux_sym_3583 D.n ℂ) (x' : aux_sym_3583 D'.n ℂ) : (aux_sym_2382 D D').e2 (aux_sym_5035 x x') = aux_sym_6869 ℂ (D.e2 x, D'.e2 x') := by
  have e : aux_sym_6869 ℂ (D.e2 x, D'.e2 x') = 1 + aux_sym_6869 ℂ (ad D.L ℂ x, ad D'.L ℂ x') + (2 : ℂ)⁻¹ • aux_sym_6869 ℂ (ad D.L ℂ x, ad D'.L ℂ x') ^ 2 := by
    rw [← map_pow, ← map_smul, ← map_one (aux_sym_6869 ℂ), ← map_add, ← map_add]; rfl
  rw [e, ← aux_eq_lem_1883]; rfl
theorem aux_eq_lem_3846 (ch : N.aux_sym_8136) {y x : aux_sym_3583 D.n ℝ} {y' x' : aux_sym_3583 D'.n ℝ} (a : y ∈ D.X) (b : x ∈ D.X) (a' : y' ∈ D'.X) (b' : x' ∈ D'.X) :
    (aux_sym_2382 D D').co (aux_sym_5035 y y') (aux_sym_5035 x x') = aux_sym_5035 (D.co y x) (D'.co y' x') := by
  have e : aux_sym_5035 (D.co y x) (D'.co y' x') = Complex.I • ((aux_sym_6869 ℂ (D.pm x, D'.pm x') * aux_sym_6869 ℂ (D.pm y, D'.pm y') +
      (1 - aux_sym_6869 ℂ (D.pm x, D'.pm x')) * (1 - aux_sym_6869 ℂ (D.pm y, D'.pm y')))⁻¹ *ᵥ (aux_sym_6869 ℂ (D.pm x, D'.pm x') *ᵥ aux_sym_5035 (aux_sym_135 y) (aux_sym_135 y'))) := by
    have i := aux_eq_lem_9207 (((ch D).1 y a).2 x b).2.2.1 (((ch D').1 y' a').2 x' b').2.2.1
    rw [← map_one (aux_sym_6869 ℂ), ← map_sub, ← map_sub, ← map_mul, ← map_mul, ← map_add]
    refine Eq.trans ?_ (congrArg (fun M => Complex.I • (M *ᵥ (aux_sym_6869 ℂ (D.pm x, D'.pm x') *ᵥ aux_sym_5035 (aux_sym_135 y) (aux_sym_135 y')))) i.symm)
    rw [aux_eq_lem_2886, aux_eq_lem_2886, aux_eq_lem_10558]; rfl
  rw [e, ← complex_eq_lem_566, ← complex_eq_lem_566, ← aux_eq_lem_7802]; rfl
theorem aux_sym_4150 (D : AuxStruct54) : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
theorem aux_eq_lem_6504 (ch : N.aux_sym_8136) {x : aux_sym_3583 D.n ℝ} {x' : aux_sym_3583 D'.n ℝ} (b : x ∈ D.X) (b' : x' ∈ D'.X) :
    (aux_sym_2382 D D').co (aux_sym_2382 D D').y₀ (aux_sym_5035 x x') = aux_sym_5035 (D.co D.y₀ x) (D'.co D'.y₀ x') := aux_eq_lem_3846 ch (aux_sym_4150 D) b (aux_sym_4150 D') b'
theorem complex_eq_lem_499 (ch : N.aux_sym_8136) {x : aux_sym_3583 D.n ℝ} {x' : aux_sym_3583 D'.n ℝ} (b : x ∈ D.X) (b' : x' ∈ D'.X) (g : aux_sym_5046 D.n ℂ) (g' : aux_sym_5046 D'.n ℂ) :
    (aux_sym_2382 D D').aux_sym_9256 (aux_sym_6869 ℂ (g, g')) (aux_sym_5035 x x') = D.aux_sym_9256 g x * D'.aux_sym_9256 g' x' := by
  have e : D.aux_sym_9256 g x * D'.aux_sym_9256 g' x' = (aux_sym_6869 ℂ (D.aux_sym_68 D.y₀, D'.aux_sym_68 D'.y₀) * aux_sym_6869 ℂ (g, g') * aux_sym_6869 ℂ (D.e2 (D.co D.y₀ x), D'.e2 (D'.co D'.y₀ x')) *
      aux_sym_6869 ℂ (D.aux_sym_68 D.y₀, D'.aux_sym_68 D'.y₀) + (1 - aux_sym_6869 ℂ (D.aux_sym_68 D.y₀, D'.aux_sym_68 D'.y₀))).det := by
    rw [← map_one (aux_sym_6869 ℂ), ← map_sub, ← map_mul, ← map_mul, ← map_mul, ← map_add, det_eq_lem_39]; rfl
  rw [e, ← complex_eq_lem_518, ← complex_eq_lem_179, ← aux_eq_lem_6504 ch b b']; rfl
theorem norm_le_lem_144 {n n' : ℕ} (x : aux_sym_3583 n ℝ) (x' : aux_sym_3583 n' ℝ) : 1 + ‖aux_sym_5035 x x'‖ ≤ (1 + ‖x‖) * (1 + ‖x'‖) := by
  have a := norm_nonneg x
  have b := norm_nonneg x'
  have : ‖aux_sym_5035 x x'‖ ≤ ‖x‖ + ‖x'‖ := (pi_norm_le_iff_of_nonneg (add_nonneg a b)).2 fun i => by
    obtain ⟨i | i, rfl⟩ := (aux_sym_2758 n n').surjective i
    · rw [aux_eq_lem_15578]; exact (norm_le_pi_norm x i).trans (le_add_of_nonneg_right b)
    · rw [aux_eq_lem_15578]; exact (norm_le_pi_norm x' i).trans (le_add_of_nonneg_left a)
  nlinarith [mul_nonneg a b]
theorem complex_deriv_lem_37 {n n' : ℕ} : Differentiable ℂ fun p : aux_sym_3583 n ℂ × aux_sym_3583 n' ℂ => aux_sym_5035 p.1 p.2 :=
  (LinearMap.toContinuousLinearMap (linearMapDef_122 ℂ (n := n) (n' := n'))).differentiable
theorem aux_sym_6938 {f : aux_sym_3583 (D.n + D'.n) ℝ → ℂ} {C : ℝ} {k : ℕ} (h : ∀ y ∈ (aux_sym_2382 D D').X, ‖f y‖ ≤ C * (1 + ‖y‖) ^ k)
    {x : aux_sym_3583 D.n ℝ} {x' : aux_sym_3583 D'.n ℝ} (b : x ∈ D.X) (b' : x' ∈ D'.X) : ‖f (aux_sym_5035 x x')‖ ≤ |C| * ((1 + ‖x‖) * (1 + ‖x'‖)) ^ k :=
  (h _ ((aux_iff_lem_1557 x x').2 ⟨b, b'⟩)).trans (mul_le_mul (le_abs_self C)
    (pow_le_pow_left₀ (add_nonneg zero_le_one (norm_nonneg _)) (norm_le_lem_144 x x') k)
    (pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) k) (abs_nonneg C))
theorem aux_mem_lem_499 (ch : N.aux_sym_8136) {f : aux_sym_3583 (D.n + D'.n) ℝ → ℂ} (h : f ∈ (aux_sym_2382 D D').aux_sym_4913) {x' : aux_sym_3583 D'.n ℝ} (b' : x' ∈ D'.X) :
    (fun x => f (aux_sym_5035 x x')) ∈ D.aux_sym_4913 := by
  obtain ⟨⟨φ, d, e⟩, C, k, c⟩ := h
  refine ⟨⟨φ ∘ fun ξ => aux_sym_5035 ξ (D'.co D'.y₀ x'), d.comp (complex_deriv_lem_37.comp (differentiable_id.prodMk (differentiable_const _))).differentiableOn ?_,
    fun x b => (e _ ((aux_iff_lem_1557 x x').2 ⟨b, b'⟩)).trans (congrArg φ (aux_eq_lem_6504 ch b b'))⟩, |C| * (1 + ‖x'‖) ^ k, k, fun x b =>
      (aux_sym_6938 c b b').trans_eq (by rw [mul_pow]; ring)⟩
  rintro _ ⟨x, b, rfl⟩
  exact ⟨aux_sym_5035 x x', (aux_iff_lem_1557 x x').2 ⟨b, b'⟩, aux_eq_lem_6504 ch b b'⟩
theorem aux_mem_lem_982 (ch : N.aux_sym_8136) {f : aux_sym_3583 (D.n + D'.n) ℝ → ℂ} (h : f ∈ (aux_sym_2382 D D').aux_sym_4913) {x : aux_sym_3583 D.n ℝ} (b : x ∈ D.X) :
    (fun x' => f (aux_sym_5035 x x')) ∈ D'.aux_sym_4913 := by
  obtain ⟨⟨φ, d, e⟩, C, k, c⟩ := h
  refine ⟨⟨φ ∘ fun ξ => aux_sym_5035 (D.co D.y₀ x) ξ, d.comp (complex_deriv_lem_37.comp ((differentiable_const _).prodMk differentiable_id)).differentiableOn ?_,
    fun x' b' => (e _ ((aux_iff_lem_1557 x x').2 ⟨b, b'⟩)).trans (congrArg φ (aux_eq_lem_6504 ch b b'))⟩, |C| * (1 + ‖x‖) ^ k, k, fun x' b' =>
      (aux_sym_6938 c b b').trans_eq (by rw [mul_pow]; ring)⟩
  rintro _ ⟨x', b', rfl⟩
  exact ⟨aux_sym_5035 x x', (aux_iff_lem_1557 x x').2 ⟨b, b'⟩, aux_eq_lem_6504 ch b b'⟩
theorem complex_eq_lem_617 (ch : N.aux_sym_8136) (lv : F.aux_sym_3085) {M k : ℕ} (h3 : 3 ∣ M) {f : aux_sym_3583 (D.n + D'.n) ℝ → ℂ} (h : (aux_sym_2382 D D').AuxStruct153 M k f)
    {γ δ} (g : γ ∈ D.aux_sym_5807 M) (g' : δ ∈ D'.aux_sym_5807 M) {x : aux_sym_3583 D.n ℝ} {x' : aux_sym_3583 D'.n ℝ} (b : x ∈ D.X) (b' : x' ∈ D'.X) :
    f (aux_sym_5035 (aux_sym_47 γ x) (aux_sym_47 δ x')) = (D.aux_sym_9256 (aux_sym_7426 ℂ γ) x * D'.aux_sym_9256 (aux_sym_7426 ℂ δ) x') ^ k * f (aux_sym_5035 x x') := by
  rw [← aux_eq_lem_1239, ← complex_eq_lem_499 ch b b', ← aux_lem_32126]
  exact h.2 _ ((aux_iff_lem_81 lv h3 _).2 ⟨γ, g, δ, g', rfl⟩) _ ((aux_iff_lem_1557 x x').2 ⟨b, b'⟩)
theorem aux_lem_24414 (ch : N.aux_sym_8136) (cn : aux_sym_10665.auxDef_10560) (lv : F.aux_sym_3085) {M k : ℕ} (h3 : 3 ∣ M) {f : aux_sym_3583 (D.n + D'.n) ℝ → ℂ}
    (h : (aux_sym_2382 D D').AuxStruct153 M k f) {x' : aux_sym_3583 D'.n ℝ} (b' : x' ∈ D'.X) : D.AuxStruct153 M k fun x => f (aux_sym_5035 x x') :=
  ⟨aux_mem_lem_499 ch h.1 b', fun γ g x b => by
    have := complex_eq_lem_617 ch lv h3 h g (one_mem _) b b'
    rwa [aux_sym_122.aux_sym_324, aux_eq_lem_9070, aux_sym_10665.P.aux_eq_lem_13875 cn b', mul_one] at this⟩
theorem aux_lem_877 (ch : N.aux_sym_8136) (cn : aux_sym_10665.auxDef_10560) (lv : F.aux_sym_3085) {M k : ℕ} (h3 : 3 ∣ M) {f : aux_sym_3583 (D.n + D'.n) ℝ → ℂ}
    (h : (aux_sym_2382 D D').AuxStruct153 M k f) {x : aux_sym_3583 D.n ℝ} (b : x ∈ D.X) : D'.AuxStruct153 M k fun x' => f (aux_sym_5035 x x') :=
  ⟨aux_mem_lem_982 ch h.1 b, fun γ g x' b' => by
    have := complex_eq_lem_617 ch lv h3 h (one_mem _) g b b'
    rwa [aux_sym_122.aux_sym_324, aux_eq_lem_9070, aux_sym_10665.P.aux_eq_lem_13875 cn b, one_mul] at this⟩

end aux_sym_6671.aux_sym_4804
