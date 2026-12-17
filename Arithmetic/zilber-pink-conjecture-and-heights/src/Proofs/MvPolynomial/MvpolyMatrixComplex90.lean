import Proofs.MvPolynomial.MvpolyMatrixSubgroup
import Proofs.MvPolynomial.MvpolyMatrixTrace5
import Proofs.Norm.NormExpLog2
import Proofs.MvPolynomial.MvpolyMatrixComplexLe13
import Proofs.MvPolynomial.MvpolyMatrixSubgroup18
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleDefs
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.N
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_6091
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14)
open MvPolynomial (eval)
open aux_sym_2832.aux_sym_7288.aux_sym_7279 (aux_decl_967 aux_sym_1455 auxDef_378 auxDef_3622)
variable {g r : ℕ}

def aux_sym_207 {ι E : Type} [Norm E] (k : ℕ) (B : ι → ℝ) (f : ι → E) : Prop := ∀ i, ‖f i‖ ≤ B i ^ k
def aux_sym_5904 {ι m n E : Type} [Norm E] (k : ℕ) (B : ι → ℝ) (F : ι → Matrix m n E) : Prop := ∀ p q, aux_sym_207 k B fun i => F i p q
def aux_sym_5258 {ι : Type} (R : ℕ) (B : ι → ℝ) : Prop := ∀ i, 2 ≤ B i ∧ (R : ℝ) ≤ B i
section
variable {ι E E' m n l k : Type} {B : ι → ℝ} [NormedRing E] [NormedRing E'] {f f' : ι → E} {a b c d R : ℕ}
theorem aux_sym_207.aux_sym_224 {f' : ι → E'} (h : aux_sym_207 a B f) (e : ∀ i, ‖f' i‖ ≤ ‖f i‖) : aux_sym_207 a B f' := fun i => (e i).trans (h i)
theorem aux_sym_207.self (h : ∀ i, ‖f i‖ ≤ B i) : aux_sym_207 1 B f := fun i => by simpa using h i
theorem aux_sym_207.mul (h : aux_sym_207 a B f) (h' : aux_sym_207 b B f') : aux_sym_207 (a + b) B fun i => f i * f' i := fun i => (norm_mul_le _ _).trans (by
  rw [pow_add]; exact mul_le_mul (h i) (h' i) (norm_nonneg _) ((norm_nonneg _).trans (h i)))
theorem aux_sym_207.pow {f : ι → ℝ} (h : aux_sym_207 a B f) (c : ℕ) : aux_sym_207 (a * c) B fun i => f i ^ c := fun i => by
  rw [norm_pow, pow_mul]; exact pow_le_pow_left₀ (norm_nonneg _) (h i) c
theorem aux_sym_207.aux_sym_303 {x : E} (h : ‖x‖ ≤ 1) : aux_sym_207 0 B fun _ => x := fun _ => by rwa [pow_zero]
theorem aux_sym_5904.congr {F F' : ι → Matrix m n E} (h : aux_sym_5904 a B F) (e : ∀ i, F' i = F i) : aux_sym_5904 a B F' := by rwa [funext e]
theorem aux_sym_5904.aux_sym_191 {F : ι → Matrix m n E} (h : aux_sym_5904 a B F) : aux_sym_5904 a B fun i => -F i := fun p q =>
  (h p q).aux_sym_224 fun _ => (norm_neg _).le
theorem aux_sym_5904.aux_sym_79 {F : ι → Matrix m n E} (h : aux_sym_5904 a B F) : aux_sym_5904 a B fun i => (F i)ᵀ := fun p q => h q p
theorem aux_sym_5904.sub' {F : ι → Matrix m n E} (h : aux_sym_5904 a B F) (x : l → m) (y : k → n) : aux_sym_5904 a B fun i => (F i).submatrix x y :=
  fun _ _ => h _ _
theorem aux_sym_5904.map {F : ι → Matrix m n E} (h : aux_sym_5904 a B F) {φ : E → E'} (e : ∀ x, ‖φ x‖ ≤ ‖x‖) : aux_sym_5904 a B fun i => (F i).map φ :=
  fun p q => (h p q).aux_sym_224 fun _ => e _
theorem aux_sym_5904.aux_sym_256 : aux_sym_5904 0 B fun _ => (0 : Matrix m n E) := fun _ _ => aux_sym_207.aux_sym_303 (norm_zero.trans_le zero_le_one)
theorem aux_sym_5904.aux_sym_62 [DecidableEq m] [NormOneClass E] : aux_sym_5904 0 B fun _ => (1 : Matrix m m E) := fun p q => aux_sym_207.aux_sym_303 (by
  rw [Matrix.one_apply]; split_ifs <;> simp)
theorem aux_sym_5904.aux_sym_4775 {E : Type} [NormedCommRing E] [NormOneClass E] : aux_sym_5904 0 B fun _ => J (Fin g) E := by
  rintro (p | p) (q | q)
  exacts [aux_sym_5904.aux_sym_256 p q, aux_sym_5904.aux_sym_62.aux_sym_191 p q, aux_sym_5904.aux_sym_62 p q, aux_sym_5904.aux_sym_256 p q]
theorem aux_sym_5904.smul {F : ι → Matrix m n E} (h : aux_sym_5904 a B F) {x : E} (e : ‖x‖ ≤ 1) : aux_sym_5904 (0 + a) B fun i => x • F i := fun p q =>
  (aux_sym_207.aux_sym_303 e).mul (h p q)
theorem aux_sym_5904.of_matrix_lem_32 {F : ι → Matrix m n E} {K : ι → ℝ} (h : aux_sym_207 a B K) (e : ∀ i, aux_sym_5701 (K i) (F i)) :
    aux_sym_5904 a B F := fun p q => h.aux_sym_224 fun i => (e i p q).trans (le_abs_self _)
theorem aux_sym_5904.aux_sym_152 {F : ι → Matrix m n ℂ} (h : aux_sym_5904 a B F) : aux_sym_5904 a B fun i => (F i).map re := h.map abs_re_le_norm
theorem aux_sym_5904.aux_decl_375 {F : ι → Matrix m n ℂ} (h : aux_sym_5904 a B F) : aux_sym_5904 a B fun i => (F i).map im := h.map abs_im_le_norm
theorem aux_sym_5904.aux_sym_267 {F : ι → Matrix m n ℝ} (h : aux_sym_5904 a B F) : aux_sym_5904 a B fun i => aux_sym_267 (F i) := h.map fun x => (norm_real x).le
theorem aux_sym_5904.aux_sym_2926 {F : ι → Matrix m n E} (h : aux_sym_5904 a B F) (e : a ≤ 65536 := by decide) :
    ∃ c ≤ 65536, ∀ i, aux_sym_5701 (B i ^ c) (F i) := ⟨a, e, fun i p q => h p q i⟩
variable (hB : aux_sym_5258 R B)
include hB
theorem aux_sym_207.mono (h : aux_sym_207 a B f) (e : a ≤ b) : aux_sym_207 b B f := fun i =>
  (h i).trans (pow_le_pow_right₀ (one_le_two.trans (hB i).1) e)
theorem aux_sym_207.aux_sym_121 (x : E) (c : ℕ) (h : ‖x‖ ≤ c := by norm_num) : aux_sym_207 c B fun _ => x := fun i =>
  h.trans (le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two (hB i).1 c))
theorem aux_sym_207.const (x : ℝ) (h0 : 0 ≤ x) (h : x ≤ R) : aux_sym_207 1 B fun _ => x := aux_sym_207.self fun i =>
  (Real.norm_of_nonneg h0).trans_le (h.trans (hB i).2)
theorem aux_sym_207.aux_decl_6 : aux_sym_207 1 B B := aux_sym_207.self fun i => (Real.norm_of_nonneg (zero_le_two.trans (hB i).1)).le
theorem aux_sym_207.add (h : aux_sym_207 a B f) (h' : aux_sym_207 b B f') : aux_sym_207 (a + b + 1) B fun i => f i + f' i := fun i => by
  have a1 := h.mono hB (Nat.le_add_right a b) i
  have a2 := h'.mono hB (Nat.le_add_left b a) i
  refine (norm_add_le _ _).trans ?_
  rw [pow_succ]
  nlinarith [(hB i).1, (norm_nonneg _).trans a1]
theorem aux_sym_5904.aux_sym_97 {F₁ : ι → Matrix m n E} {F₂ : ι → Matrix m k E} {F₃ : ι → Matrix l n E} {F₄ : ι → Matrix l k E}
    (h₁ : aux_sym_5904 a B F₁) (h₂ : aux_sym_5904 b B F₂) (h₃ : aux_sym_5904 c B F₃) (h₄ : aux_sym_5904 d B F₄) :
    aux_sym_5904 (a + b + c + d) B fun i => fromBlocks (F₁ i) (F₂ i) (F₃ i) (F₄ i) := by
  rintro (p | p) (q | q)
  exacts [(h₁ p q).mono hB (by omega), (h₂ p q).mono hB (by omega), (h₃ p q).mono hB (by omega), (h₄ p q).mono hB (by omega)]
theorem aux_sym_5904.aux_sym_3327 {F₁ : ι → Matrix m n E} {F₂ : ι → Matrix m k E} (h₁ : aux_sym_5904 a B F₁) (h₂ : aux_sym_5904 b B F₂) :
    aux_sym_5904 (a + b) B fun i => fromCols (F₁ i) (F₂ i) := by
  rintro p (q | q)
  exacts [(h₁ p q).mono hB (by omega), (h₂ p q).mono hB (by omega)]
theorem aux_sym_5904.aux_sym_6674 {F₁ : ι → Matrix m n E} {F₂ : ι → Matrix k n E} (h₁ : aux_sym_5904 a B F₁) (h₂ : aux_sym_5904 b B F₂) :
    aux_sym_5904 (a + b) B fun i => fromRows (F₁ i) (F₂ i) := by
  rintro (p | p) q
  exacts [(h₁ p q).mono hB (by omega), (h₂ p q).mono hB (by omega)]
theorem aux_sym_5904.add {F F' : ι → Matrix m n E} (h : aux_sym_5904 a B F) (h' : aux_sym_5904 b B F') : aux_sym_5904 (a + b + 1) B fun i => F i + F' i :=
  fun p q => aux_sym_207.add hB (h p q) (h' p q)
theorem aux_sym_5904.aux_sym_60 {F F' : ι → Matrix m n E} (h : aux_sym_5904 a B F) (h' : aux_sym_5904 b B F') : aux_sym_5904 (a + b + 1) B fun i => F i - F' i :=
  (aux_sym_5904.add hB h h'.aux_sym_191).congr fun _ => sub_eq_add_neg _ _
theorem aux_sym_5904.mul [Fintype n] {F : ι → Matrix m n E} {F' : ι → Matrix n k E} (h : aux_sym_5904 a B F) (h' : aux_sym_5904 b B F')
    (e : Fintype.card n ≤ R := by simp only [Fintype.card_sum, Fintype.card_fin]; omega) :
    aux_sym_5904 (a + b + 1) B fun i => F i * F' i := fun p q i => by
  refine (norm_sum_le_of_le Finset.univ fun x _ => (h p x).mul (h' x q) i).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, pow_succ', Finset.card_univ]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 e).trans (hB i).2) (pow_nonneg (zero_le_two.trans (hB i).1) _)
theorem aux_sym_5904.aux_sym_822 {τ : ι → aux_sym_3628 g} (h : aux_sym_5904 a B τ) (h' : aux_sym_5904 b B fun i => ((τ i).map Complex.im)⁻¹) (e : g + 1 ≤ R := by omega) :
    aux_sym_5904 (5 * (a + b + 1)) B fun i => aux_sym_822 (τ i) := fun p q => (aux_sym_5904.aux_sym_97 hB (h.aux_sym_152.mul hB h')
  (h.aux_decl_375.add hB ((h.aux_sym_152.mul hB h').mul hB h.aux_sym_152)).aux_sym_191 h' (h'.mul hB h.aux_sym_152).aux_sym_191 p q).mono hB (by omega)
theorem aux_sym_5904.aux_sym_3150 {x : ι → ℂ} (h : aux_sym_207 a B x) : aux_sym_5904 (0 + 0 + 0 + (a + 0)) B fun i => aux_sym_161 g (x i • (1 : aux_sym_3628 r)) :=
  (aux_sym_5904.aux_sym_97 hB aux_sym_5904.aux_sym_256 aux_sym_5904.aux_sym_256 aux_sym_5904.aux_sym_256 fun p q => h.mul (aux_sym_5904.aux_sym_62 p q)).sub' _ _
theorem aux_sym_5904.aux_sym_4985 {τ : ι → aux_sym_3628 g} (h : ∀ i, τ i ∈ aux_sym_5808 g ∧ aux_sym_5701 (B i) (aux_sym_9078.aux_sym_822 (τ i))) (e : g + 1 ≤ R := by omega) :
    aux_sym_5904 (1 + 1 * 2) B τ := aux_sym_5904.of_matrix_lem_32 ((aux_sym_207.const hB ((g : ℝ) + 1) (by positivity) (by exact_mod_cast e)).mul
  ((aux_sym_207.aux_decl_6 hB).pow 2)) fun i => aux_lem_30708 _ (h i).1 _ (one_le_two.trans (hB i).1) (h i).2
end
theorem aux_sym_514 : ‖(2 : ℂ)⁻¹‖ ≤ 1 := by norm_num
theorem aux_sym_3241 : ‖(2 * I)⁻¹‖ ≤ 1 := by norm_num
theorem aux_sym_4352 : ‖(2 : ℝ)⁻¹‖ ≤ 1 := by norm_num
theorem aux_sym_5010 : ‖(2 : ℚ)⁻¹‖ ≤ 1 := by rw [← Rat.norm_cast_real]; norm_num
theorem aux_le_lem_10068 {B : ℝ} {R : ℕ} (hR : aux_sym_3620.aux_sym_6058 R) (h : 2 ≤ B) : B ≤ B ^ R ∧ 2 ≤ B ^ R ∧ (R : ℝ) ≤ B ^ R :=
  have a := le_self_pow₀ (one_le_two.trans h) (lt_of_lt_of_le (by norm_num) hR).ne'
  ⟨a, h.trans a, le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two h R)⟩
theorem aux_sym_10909 {R c : ℕ} (hR : aux_sym_3620.aux_sym_6058 R) (h : c ≤ 65536) : R * c ≤ aux_sym_3620.E 1 R :=
  aux_sym_3620.aux_sym_10407 hR (aux_sym_3620.Le.mul (aux_sym_3620.Le.aux_decl_256 le_rfl) (aux_sym_3620.Le.aux_lem_283 h))

theorem aux_lem_24584 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_4350 : aux_sym_5475.aux_sym_2033) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014) : auxDef_378 := by
  intro g r R₀ hF₀
  have hl := hF₀.lin
  let ι := {x : ℝ × complexDef_360 (g + r) × ℝ // x.2.1 ∈ aux_sym_7103 (g + r) ∧ (2 ≤ x.2.2 ∧ R₀ ≤ x.2.2) ∧ |x.1| ≤ x.2.2 ∧ aux_sym_5701 x.2.2 (aux_sym_10930 x.2.1)}
  let B : ι → ℝ := fun i => i.1.2.2
  have hB : aux_sym_5258 R₀ B := fun i => i.2.2.1
  let T : ι → aux_sym_3628 (g + r) := fun i => aux_decl_967 i.1.1 i.1.2.1
  have p1 : aux_sym_5904 _ B T := (aux_sym_5904.aux_sym_4985 hB fun i : ι => ⟨i.2.1, i.2.2.2.2⟩).add hB
    (aux_sym_5904.aux_sym_3150 hB (aux_sym_207.self fun i => by simpa using i.2.2.2.1))
  have p2 : aux_sym_5904 _ B fun i => aux_sym_358 (T i) := p1.sub' _ _
  have aux_sym_838 : aux_sym_5904 _ B fun i => ((aux_sym_358 (T i)).map im)⁻¹ := aux_sym_5904.of_matrix_lem_32 (aux_sym_207.aux_decl_6 hB) fun i => by
    rw [show aux_sym_358 (T i) = aux_sym_358 (sym i.1.2.1) from aux_eq_lem_3622 _ _]
    refine of_matrix_lem_149 (aux_mem_lem_1075 i.2.1).2.2 (zero_le_two.trans (hB i).1) fun x a => ?_
    have := aux_le_lem_8356 l1 i.2.1 i.2.2.2.2 (Fin.append x 0) (Fin.castAdd r a)
    rwa [aux_eq_lem_1835, Fin.append_left] at this
  have aux_sym_2364 : aux_sym_5904 _ B fun i => aux_sym_5578 (T i) := p1.sub' _ _
  have aux_sym_7726 : aux_sym_5904 _ B fun i => aux_sym_4028 (T i) := aux_sym_5904.aux_sym_6674 hB (aux_sym_2364.aux_sym_152.aux_sym_60 hB (p2.aux_sym_152.mul hB (aux_sym_838.mul hB aux_sym_2364.aux_decl_375))) (aux_sym_838.mul hB aux_sym_2364.aux_decl_375).aux_sym_191
  have aux_sym_8279 : aux_sym_5904 _ B fun i => aux_sym_267 (aux_sym_4028 (T i)).toRows₂ := aux_sym_5904.aux_sym_267 fun p q => aux_sym_7726 (.inr p) q
  have aux_sym_9678 : aux_sym_5904 _ B fun i => aux_sym_9323 (T i) := (p1.sub' _ _).add hB (((aux_sym_8279.aux_sym_79.mul hB aux_sym_2364).add hB (aux_sym_2364.aux_sym_79.mul hB aux_sym_8279)).smul aux_sym_514)
  obtain ⟨c, k₁, hc⟩ := (aux_sym_5904.aux_sym_97 hB (aux_sym_5904.aux_sym_97 hB p1 aux_sym_5904.aux_sym_256 aux_sym_5904.aux_sym_256 aux_sym_9678) aux_sym_5904.aux_sym_256 aux_sym_5904.aux_sym_256
    (aux_sym_5904.aux_sym_3327 hB (p2.aux_sym_822 hB aux_sym_838).aux_sym_267 aux_sym_7726.aux_sym_267)).aux_sym_2926
  refine ⟨R₀ * c, aux_sym_10909 hF₀.aux_sym_7269 k₁, fun lam w hw => ⟨aux_mem_lem_1515 (aux_mem_lem_1075 hw) (of_complex_lem_378 _), fun γ hγ => ?_, fun B h1 h2 h3 => ?_⟩⟩
  · rw [aux_decl_967, aux_decl_967, aux_eq_lem_10794 aux_sym_4350 γ w hw, (aux_eq_lem_2325 aux_sym_1247 aux_sym_1112 aux_sym_9946 hγ (aux_mem_lem_1075 hw)).2.2 _ (of_complex_lem_378 _)]
  · have b := aux_le_lem_10068 hF₀.aux_sym_7269 h1
    have := hc ⟨(lam, w, B ^ R₀), hw, b.2, h2.trans b.1, aux_lem_804 h3 b.1⟩
    rw [pow_mul]
    exact ⟨fun p q => this (.inl (.inl p)) (.inl (.inl q)), fun p q => (norm_real _).ge.trans (this (.inr p) (.inr (.inl q))),
      fun p q => (norm_real _).ge.trans (this (.inr p) (.inr (.inr q))), fun p q => this (.inl (.inr p)) (.inl (.inr q))⟩

theorem aux_le_lem_2603 (l1 : AuxNs382) (aux_sym_9946 : auxDef_13014) (aux_sym_3185 : auxDef_11251) (g r R₀ : ℕ) (hF₀ : AuxStruct153 (g + r) R₀) : ∃ c : ℕ, c ≤ aux_sym_3620.E 1 R₀ ∧
    ∀ T ∈ aux_sym_10858 g r, ∀ lam B : ℝ, 2 ≤ B → |lam + 1| ≤ B →
    auxDef_2162 lam T → aux_sym_5701 B (aux_sym_8744 T) → aux_sym_5701 (B ^ c) (aux_sym_822 (up (lam + 1) T)) := by
  have hl := hF₀.lin
  let ι := {x : ℝ × aux_sym_3628 (g + r) × ℝ // x.2.1 ∈ aux_sym_10858 g r ∧ (2 ≤ x.2.2 ∧ R₀ ≤ x.2.2) ∧
    |x.1 + 1| ≤ x.2.2 ∧ auxDef_2162 x.1 x.2.1 ∧ aux_sym_5701 x.2.2 (aux_sym_8744 x.2.1)}
  let B : ι → ℝ := fun i => i.1.2.2
  have hB : aux_sym_5258 R₀ B := fun i => i.2.2.1
  let T : ι → aux_sym_3628 (g + r) := fun i => i.1.2.1
  have hg : ∀ i : ι, aux_sym_5701 (B i) (aux_sym_241 I (aux_sym_267 (aux_sym_822 (aux_sym_358 (T i)))) (I • aux_sym_267 (aux_sym_4028 (T i)) - aux_sym_267 (aux_sym_822 (aux_sym_358 (T i)) * aux_sym_4028 (T i)))
      ((2 * I) • aux_sym_9323 (T i) - (2 : ℂ)⁻¹ • aux_sym_267 (aux_sym_6869 (aux_sym_4028 (T i)) (aux_sym_822 (aux_sym_358 (T i)) * aux_sym_4028 (T i))))) := fun i =>
    (aux_sym_3185 g r _ i.2.1).2.2.1 ▸ i.2.2.2.2.2
  have aux_sym_8407 : ∀ i, aux_sym_5701 (B i) (aux_sym_822 (aux_sym_358 (T i))) := fun i p q => by
    have := hg i (aux_sym_7858 g r (.inl p)) (aux_sym_7858 g r (.inl q))
    rw [(aux_eq_lem_7026 _ _ _ _).1] at this
    exact (norm_real _).ge.trans this
  have p1 : aux_sym_5904 _ B fun i => aux_sym_822 (aux_sym_358 (T i)) := aux_sym_5904.of_matrix_lem_32 (aux_sym_207.aux_decl_6 hB) aux_sym_8407
  have p2 : aux_sym_5904 _ B fun i => aux_sym_358 (T i) := aux_sym_5904.aux_sym_4985 hB fun i => ⟨i.2.1.2, aux_sym_8407 i⟩
  have aux_sym_838 : aux_sym_5904 _ B fun i => aux_sym_4028 (T i) := aux_sym_5904.of_matrix_lem_32 (aux_sym_207.aux_decl_6 hB) fun i p q => by
    have := (abs_im_le_norm _).trans (hg i (aux_sym_7858 g r (.inl p)) (aux_sym_7858 g r (.inr (.inr q))))
    rw [(aux_eq_lem_7026 _ _ _ _).2.1] at this
    simpa [aux_sym_267] using this
  have aux_sym_2364 : aux_sym_5904 _ B fun i => (2 * I) • aux_sym_9323 (T i) - (2 : ℂ)⁻¹ • aux_sym_267 (aux_sym_6869 (aux_sym_4028 (T i)) (aux_sym_822 (aux_sym_358 (T i)) * aux_sym_4028 (T i))) :=
    aux_sym_5904.of_matrix_lem_32 (aux_sym_207.aux_decl_6 hB) fun i p q => by
      have := hg i (aux_sym_7858 g r (.inr (.inl p))) (aux_sym_7858 g r (.inr (.inr q)))
      rwa [(aux_eq_lem_7026 _ _ _ _).2.2] at this
  have aux_sym_7726 := p1.mul hB aux_sym_838
  have aux_sym_8279 : aux_sym_5904 _ B fun i => aux_sym_6869 (aux_sym_4028 (T i)) (aux_sym_822 (aux_sym_358 (T i)) * aux_sym_4028 (T i)) :=
    ((aux_sym_7726.aux_sym_79.mul hB aux_sym_5904.aux_sym_4775).mul hB aux_sym_838).aux_sym_60 hB ((aux_sym_838.aux_sym_79.mul hB aux_sym_5904.aux_sym_4775).mul hB aux_sym_7726)
  have aux_sym_9678 : aux_sym_5904 _ B fun i => aux_sym_9323 (T i) := ((aux_sym_2364.add hB (aux_sym_8279.aux_sym_267.smul aux_sym_514)).smul aux_sym_3241).congr fun i => by
    rw [sub_add_cancel, inv_smul_smul₀ (mul_ne_zero two_ne_zero I_ne_zero)]
  have aux_sym_9482 : aux_sym_5904 _ B fun i => aux_sym_9036 (aux_sym_358 (T i)) * aux_sym_267 (aux_sym_4028 (T i)) := (aux_sym_5904.aux_sym_3327 hB aux_sym_5904.aux_sym_62 p2.aux_sym_191).mul hB aux_sym_838.aux_sym_267
  have h_step_15049 : aux_sym_5904 _ B fun i => aux_sym_267 (aux_sym_4028 (T i)).toRows₂ := aux_sym_5904.aux_sym_267 fun p q => aux_sym_838 (.inr p) q
  have aux_sym_1323 : aux_sym_5904 _ B fun i => aux_sym_283 (aux_sym_358 (T i)) (aux_sym_4028 (T i)) (aux_sym_9323 (T i)) :=
    (aux_sym_5904.aux_sym_97 hB p2 aux_sym_9482 aux_sym_9482.aux_sym_79 (aux_sym_9678.aux_sym_60 hB (((h_step_15049.aux_sym_79.mul hB aux_sym_9482).add hB (aux_sym_9482.aux_sym_79.mul hB h_step_15049)).smul aux_sym_514))).sub' _ _
  have aux_sym_1492 : aux_sym_5904 _ B fun i => up (i.1.1 + 1) (T i) := (aux_sym_1323.congr fun i => ((aux_sym_9946 g r).1 _ i.2.1).1.symm).add hB
    (aux_sym_5904.aux_sym_3150 hB (aux_sym_207.self fun i => by rw [norm_mul, norm_I, mul_one, norm_real]; exact i.2.2.2.1))
  have n1 := aux_sym_207.const hB ((g + r : ℕ) : ℝ) (Nat.cast_nonneg _) (Nat.cast_le.2 hF₀.s)
  have aux_sym_4257 : aux_sym_5904 _ B fun i => ((up (i.1.1 + 1) (T i)).map im)⁻¹ := aux_sym_5904.of_matrix_lem_32
    ((aux_sym_207.aux_sym_121 hB 1 1).add hB ((aux_sym_207.aux_decl_6 hB).mul ((aux_sym_207.aux_sym_121 hB 2 2).add hB ((aux_sym_207.aux_sym_121 hB 2 2).mul (n1.mul
      (n1.mul ((aux_sym_207.aux_decl_6 hB).pow _))))))) fun i =>
    aux_lem_27025 l1 i.2.1 i.2.2.2.2.1 (zero_le_two.trans (hB i).1) (pow_nonneg (zero_le_two.trans (hB i).1) _) (aux_sym_8407 i)
      fun p q => aux_sym_1492.aux_decl_375 p q i
  obtain ⟨c', k₁, hc'⟩ := (aux_sym_1492.aux_sym_822 hB aux_sym_4257).aux_sym_2926
  refine ⟨R₀ * c', aux_sym_10909 hF₀.aux_sym_7269 k₁, fun T h1 lam B h2 h3 h4 h5 => ?_⟩
  have b := aux_le_lem_10068 hF₀.aux_sym_7269 h2
  rw [pow_mul]
  exact hc' ⟨(lam, T, B ^ R₀), h1, b.2, h3.trans b.1, h4, aux_lem_804 h5 b.1⟩

theorem aux_le_lem_10167 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014) (aux_sym_3185 : auxDef_11251) (g r R₀ : ℕ) (hF₀ : AuxStruct153 (g + r) R₀) :
    ∃ c : ℕ, c ≤ aux_sym_3620.E 1 R₀ ∧ ∀ T ∈ aux_sym_10858 g r, ∀ (lam B : ℝ)
    (γ : aux_sym_5458 (g + r)), AuxNs3229 γ → 2 ≤ B → |lam + 1| ≤ B → up lam T ∈ aux_sym_5808 (g + r) → aux_sym_5701 B (aux_sym_8744 (aux_sym_47 γ.1 T)) →
    aux_sym_5701 (B ^ c) (aux_sym_822 (aux_sym_47 γ.1 (up (lam + 1) T))) := by
  obtain ⟨c, k₁, H⟩ := aux_le_lem_2603 l1 aux_sym_9946 aux_sym_3185 g r R₀ hF₀
  refine ⟨c, k₁, fun T hT lam B γ hγ h1 h2 h3 h4 => ?_⟩
  obtain ⟨a1, -, a3⟩ := aux_eq_lem_2325 aux_sym_1247 aux_sym_1112 aux_sym_9946 hγ hT
  have := (aux_eq_lem_14648 aux_sym_1247 γ h3).1
  rw [up, a3 _ (of_complex_lem_378 _)] at this ⊢
  exact H _ a1 lam B h1 h2 (aux_lem_7791 this) h4

theorem aux_lem_24070 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_9858 : auxDef_3717) (g : ℕ) {c : ℝ} (hc : 0 < c) (R₀ : ℕ) (hR₀ : aux_sym_3620.aux_sym_6058 R₀)
    (hg₀ : g ≤ R₀) (hc₀ : c⁻¹ ≤ R₀) : ∃ K : ℝ, K ≤ aux_sym_3620.E 3 R₀ ∧ 1 ≤ K ∧ ∀ τ ∈ aux_sym_5808 g,
    ∀ (γ : aux_sym_5458 g) (B : ℝ), 1 ≤ B → aux_sym_5701 B (aux_sym_822 τ) → AuxNs143 c (aux_sym_47 γ.1 τ) → aux_sym_5701 (K * B) (aux_sym_2041 ℝ γ) := by
  obtain ⟨c', k₁, h', aux_sym_9858⟩ := aux_sym_9858 g c hc R₀ hR₀ hg₀ hc₀
  have aux_sym_5336 : 0 < c⁻¹ / c' := by positivity
  have aux_sym_5555 : 0 < c'⁻¹ / c' := by positivity
  refine ⟨1 + c⁻¹ / c' + c'⁻¹ / c', (by
    have aux_sym_3389 := fun j => aux_sym_3620.AuxNs1116.aux_decl_256 (j := j) (inv_nonneg.2 h'.le) (aux_sym_3620.aux_le_lem_10282 (k := 2) k₁)
    have aux_sym_8407 := fun j => aux_sym_3620.AuxNs1116.aux_decl_256 (j := j) (inv_nonneg.2 hc.le) (aux_sym_3620.aux_le_lem_179 2 hc₀)
    refine aux_sym_3620.aux_le_lem_10282 (aux_sym_3620.aux_decl_526 (k := 2) hR₀ ?_)
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible exact aux_sym_8407 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_448
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), by linarith, fun τ hτ γ B hB hb hr => ?_⟩
  clear k₁ hc₀ hg₀ hR₀
  obtain ⟨⟨-, -, aux_sym_9490, -⟩, -⟩ := aux_sym_9858 _ hr
  have aux_sym_3129 : ∀ i, 0 < (aux_sym_47 γ.1 τ i i).im := fun i => hc.trans_le (hr.2.1 i)
  have yb : ∀ i, (aux_sym_47 γ.1 τ i i).im ≤ c'⁻¹ * B := fun i => by
    have e : aux_sym_2041 ℝ γ *ᵥ aux_sym_2041 ℝ γ⁻¹ *ᵥ Pi.single (.inl i) 1 = Pi.single (.inl i) 1 := by
      rw [mulVec_mulVec, ← aux_eq_lem_12344, mul_inv_cancel, aux_eq_lem_1697, one_mulVec]
    obtain ⟨a, ha⟩ : ∃ a, γ⁻¹.1 a (.inl i) ≠ 0 := by
      by_contra h0
      push Not at h0
      rw [show aux_sym_2041 ℝ γ⁻¹ *ᵥ Pi.single (.inl i) 1 = 0 from funext fun a => by simp only [mulVec_single_one, col_apply, aux_sym_2041, map_apply, h0, Int.cast_zero, Pi.zero_apply], mulVec_zero] at e
      simpa using congrFun e (.inl i)
    have a1 := (aux_le_lem_7512 l1 τ hτ B hb (aux_sym_2041 ℝ γ⁻¹ *ᵥ Pi.single (.inl i) 1) a).2
    rw [← aux_eq_lem_6098 aux_sym_1247 γ τ hτ, e, aux_eq_lem_5456, mulVec_single_one] at a1
    have a2 : (1 : ℝ) ≤ (γ⁻¹.1 a (.inl i) : ℝ) ^ 2 := by exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs ha)
    have a3 : c' * aux_sym_9137 (aux_sym_47 γ.1 τ) (.inl i) (.inl i) ≤ (aux_sym_47 γ.1 τ i i).im⁻¹ :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) h'.le).trans (aux_sym_9490 (.inl i) (.inl i))
    have aux_sym_6438 : c' ≤ B * (aux_sym_47 γ.1 τ i i).im⁻¹ := by
      nlinarith [mul_le_mul_of_nonneg_left (a2.trans a1) h'.le, mul_le_mul_of_nonneg_left a3 (zero_le_one.trans hB)]
    rw [← div_eq_mul_inv, le_div_iff₀ (aux_sym_3129 i)] at aux_sym_6438
    rwa [le_inv_mul_iff₀ h']
  have aux_sym_1323 : aux_sym_5701 ((1 + c⁻¹ / c' + c'⁻¹ / c') * B) (aux_sym_9137 (aux_sym_47 γ.1 τ)) := by
    rintro (i | i) j
    · have := (le_div_iff₀' h').2 ((aux_sym_9490 (.inl i) j).trans (inv_anti₀ hc (hr.2.1 i)))
      exact this.trans (by nlinarith)
    · have := (le_div_iff₀' h').2 ((aux_sym_9490 (.inr i) j).trans (yb i))
      exact this.trans (by rw [mul_div_right_comm]; nlinarith)
  have aux_sym_1492 := aux_lem_16835 _ _ aux_sym_1323
  rw [aux_sym_9137, mul_neg, ← mul_assoc, J_squared, neg_one_mul, neg_neg] at aux_sym_1492
  have := aux_lem_13246 l1 τ _ hr.1 _ 1 (aux_sym_2041 ℝ γ) zero_le_one (fun p q => (hb p q).trans (by nlinarith)) aux_sym_1492
    (fun x => by rw [aux_eq_lem_6098 aux_sym_1247 γ τ hτ, one_pow, one_mul]) 1 le_rfl
  rwa [one_mul, mul_one] at this

theorem aux_lem_12890 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_9858 : auxDef_3717) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014) : auxDef_3622 := by
  intro g r c hc R₁ hF₁ hc₁
  obtain ⟨K, k₀, hK, H⟩ := aux_lem_24070 l1 aux_sym_1247 aux_sym_9858 g hc R₁ hF₁.aux_sym_7269 hF₁.aux_sym_73 hc₁
  have hF₀ := hF₁.up 3
  rw [← aux_sym_3620.aux_eq_lem_9873 1 3]
  generalize aux_sym_3620.E 3 R₁ = R₀ at k₀ hF₀ ⊢
  have hl := hF₀.lin
  let ι := {x : aux_sym_3628 (g + r) × aux_sym_5458 (g + r) × ℝ // x.1 ∈ aux_sym_10858 g r ∧ (2 ≤ x.2.2 ∧ R₀ ≤ x.2.2) ∧ aux_sym_1455 x.2.2 x.1 ∧ AuxNs3229 x.2.1 ∧
    auxDef_12497 c (aux_sym_47 x.2.1.1 x.1)}
  let B : ι → ℝ := fun i => i.1.2.2
  have hB : aux_sym_5258 R₀ B := fun i => i.2.2.1
  choose γ₀ b s e1 e2 aux_sym_7858 aux_sym_755 using fun i : ι => aux_eq_lem_11817 aux_sym_1247 aux_sym_1112 aux_sym_9946 i.2.2.2.2.1 i.2.1
  have p1 : aux_sym_5904 _ B fun i => aux_sym_2041 ℝ (γ₀ i) := aux_sym_5904.of_matrix_lem_32 ((aux_sym_207.const hB K (by linarith) k₀).mul (aux_sym_207.aux_decl_6 hB)) fun i =>
    H _ i.2.1.2 _ _ (one_le_two.trans (hB i).1) i.2.2.2.1.1 (by have := i.2.2.2.2.2.2.1; rwa [e2 i] at this)
  have p2 := p1.mul hB (aux_sym_5904.of_matrix_lem_32 (aux_sym_207.aux_decl_6 hB) fun i : ι => i.2.2.2.1.2.1)
  have aux_sym_838 : aux_sym_5904 _ B fun i => aux_sym_4062 (b i) := ((aux_sym_5904.of_matrix_lem_32 (F := fun i : ι => aux_sym_4028 (aux_sym_47 i.1.2.1.1 i.1.1)) (aux_sym_207.aux_sym_121 hB 1 1)
    fun i => i.2.2.2.2.2.2.2.1).aux_sym_60 hB p2).congr aux_sym_7858
  have aux_sym_2364 : aux_sym_5904 _ B fun i => (aux_sym_9323 (aux_sym_47 i.1.2.1.1 i.1.1)).map re := aux_sym_5904.of_matrix_lem_32 (aux_sym_207.aux_sym_121 hB 1 1) fun i => i.2.2.2.2.2.2.2.2
  have aux_sym_7726 : aux_sym_5904 _ B fun i => aux_sym_4062 (s i) := ((aux_sym_2364.aux_sym_60 hB (aux_sym_5904.of_matrix_lem_32 (aux_sym_207.aux_decl_6 hB) fun i : ι => i.2.2.2.1.2.2).aux_sym_152).aux_sym_60 hB
    ((((p2.aux_sym_79.mul hB aux_sym_5904.aux_sym_4775).mul hB aux_sym_838).aux_sym_60 hB ((aux_sym_838.aux_sym_79.mul hB aux_sym_5904.aux_sym_4775).mul hB p2)).smul aux_sym_4352)).congr aux_sym_755
  have aux_sym_1323 : aux_sym_5904 _ B fun i => aux_sym_345 (γ₀ i).1 := fun p q => (p1 p q).aux_sym_224 fun i =>
    ((Int.norm_cast_rat _).trans (Int.norm_cast_real _).symm).le
  have aux_sym_4257 : aux_sym_5904 _ B b := fun p q => (aux_sym_838 p q).aux_sym_224 fun i => (Rat.norm_cast_real _).ge
  have aux_sym_4065 : aux_sym_5904 _ B s := fun p q => (aux_sym_7726 p q).aux_sym_224 fun i => (Rat.norm_cast_real _).ge
  have aux_sym_3922 := aux_sym_4257.aux_sym_79.mul hB (aux_sym_5904.aux_sym_4775 (g := g) (E := ℚ))
  have h_step_35026 : aux_sym_5904 _ B fun i => aux_sym_175 (aux_sym_345 (γ₀ i).1) (b i) (s i) := aux_sym_5904.sub' (aux_sym_5904.aux_sym_97 hB aux_sym_1323 (aux_sym_5904.aux_sym_3327 hB aux_sym_5904.aux_sym_256 aux_sym_4257)
    (aux_sym_5904.aux_sym_6674 hB (aux_sym_3922.mul hB aux_sym_1323).aux_sym_191 aux_sym_5904.aux_sym_256)
    (aux_sym_5904.aux_sym_97 hB aux_sym_5904.aux_sym_62 (aux_sym_4065.aux_sym_60 hB ((aux_sym_3922.mul hB aux_sym_4257).smul aux_sym_5010)) aux_sym_5904.aux_sym_256 aux_sym_5904.aux_sym_62)) _ _
  have aux_sym_1366 : aux_sym_5904 _ B fun i => i.1.2.1.1 := fun p q => ((h_step_35026.congr e1) p q).aux_sym_224 fun i => (Int.norm_cast_rat _).ge
  have h_step_5413 : aux_sym_5904 _ B fun i => i.1.2.1⁻¹.1 := (aux_sym_5904.aux_sym_4775.aux_sym_191.mul hB aux_sym_1366.aux_sym_79).mul hB aux_sym_5904.aux_sym_4775
  obtain ⟨e, k₁, he⟩ := (aux_sym_5904.aux_sym_3327 hB aux_sym_1366 h_step_5413).aux_sym_2926
  refine ⟨R₀ * e, aux_sym_10909 hF₀.aux_sym_7269 k₁, fun T h1 γ B h2 h3 h4 h5 => ?_⟩
  have x := aux_le_lem_10068 hF₀.aux_sym_7269 h2
  have := he ⟨(T, γ, B ^ R₀), h1, x.2, ⟨aux_lem_804 h3.1 x.1, aux_lem_804 h3.2.1 x.1, aux_lem_804 h3.2.2 x.1⟩, h4, h5⟩
  rw [pow_mul]
  exact ⟨fun p q => this p (.inl q), fun p q => this p (.inr q)⟩

theorem aux_le_lem_9161 (aux_sym_1247 : AuxNs459) (aux_sym_2347 : auxDef_8332) (G R₀ : ℕ) (hF₀ : AuxStruct153 G R₀) : ∃ C : ℝ, C ≤ aux_sym_3620.E 1 R₀ ∧
    1 ≤ C ∧ ∀ τ ∈ aux_sym_5808 G, ∀ τ' ∈ aux_sym_5808 G, ∀ (α α' κ : aux_sym_5458 G) (B K : ℝ),
    1 ≤ K → aux_sym_5701 B (aux_sym_822 (aux_sym_47 α.1 τ)) → aux_sym_5701 B (aux_sym_822 (aux_sym_47 α'.1 τ')) → Eqv K τ' (aux_sym_47 κ.1 τ) → aux_sym_5701 (C * B * K) (α' * κ * α⁻¹).1 := by
  obtain ⟨C, k₁, hC, E⟩ := aux_sym_2347 G R₀ hF₀.aux_sym_7269 hF₀.s
  have am : ∀ (γ : aux_sym_5458 G), ∀ τ ∈ aux_sym_5808 G, aux_sym_47 γ.1 τ ∈ aux_sym_5808 G := fun γ τ h => by
    rw [(aux_sym_1247 G).1]; exact (((aux_sym_1247 G).2.2.2 _ ((aux_sym_1247 G).2.1 γ).1).2 τ h).1
  refine ⟨C, k₁, hC, fun τ h τ' h' α α' κ B K hK aux_sym_8407 aux_sym_6691 e p q => ?_⟩
  have := ((E _ (am α τ h)).2.2.2 _ (am α' τ' h')).1 B K (aux_sym_2041 ℝ (α' * κ * α⁻¹)) (by linarith) aux_sym_8407 aux_sym_6691 (fun x => ?_) p q
  · rw [Int.norm_eq_abs]; exact this
  have a1 := (E τ h).1 α (aux_sym_2041 ℝ α⁻¹ *ᵥ x)
  rw [mulVec_mulVec, ← aux_eq_lem_12344, mul_inv_cancel, aux_eq_lem_1697, one_mulVec] at a1
  rw [aux_eq_lem_12344, aux_eq_lem_12344, ← mulVec_mulVec, ← mulVec_mulVec, (E τ' h').1, a1]
  have a2 : aux_decl_70 τ' _ ≤ K * aux_decl_70 (aux_sym_47 κ.1 τ) _ := (e (aux_sym_2041 ℝ κ *ᵥ aux_sym_2041 ℝ α⁻¹ *ᵥ x)).2
  rw [(E τ h).1] at a2
  exact a2.trans (mul_le_mul_of_nonneg_right (by nlinarith) (aux_le_lem_4109 τ h _))

theorem aux_le_lem_5357 (c₀ c₁ c₂ c₄ : ℕ) (C : ℝ) (R₀ : ℕ) (hR₀ : aux_sym_3620.aux_sym_6058 R₀) (k₀ : c₀ ≤ R₀) (k₁ : c₁ ≤ R₀) (k₂ : c₂ ≤ R₀)
    (k₄ : c₄ ≤ R₀) (h0 : 0 ≤ C) (h_step_22847 : C ≤ R₀) : ∃ c : ℕ, c ≤ aux_sym_3620.E 1 R₀ ∧ ∀ X Y : ℝ, 2 ≤ X →
    Y = c₂ * ((X + X ^ c₁) ^ c₀ + X * X ^ c₁ + 1) + 4 * (X ^ c₁ + 2 * X + 2) + C → 2 * (Y + Y ^ c₄) ≤ X ^ c := by
  have hB : aux_sym_5258 0 fun i : {X : ℝ // 2 ≤ X} => i.1 := fun i => ⟨i.2, Nat.cast_zero.trans_le (zero_le_two.trans i.2)⟩
  have x := aux_sym_207.aux_decl_6 hB
  have w := x.pow c₁
  have y := (((aux_sym_207.aux_sym_121 hB (c₂ : ℝ) c₂).mul (((((x.add hB w).pow c₀).add hB (x.mul w))).add hB (aux_sym_207.aux_sym_121 hB 1 1))).add hB
    ((aux_sym_207.aux_sym_121 hB 4 4).mul ((w.add hB ((aux_sym_207.aux_sym_121 hB 2 2).mul x)).add hB (aux_sym_207.aux_sym_121 hB 2 2)))).add hB
    (aux_sym_207.aux_sym_121 hB C R₀ ((Real.norm_of_nonneg h0).trans_le h_step_22847))
  have hc := (aux_sym_207.aux_sym_121 hB 2 2).mul (y.add hB (y.pow c₄))
  refine ⟨_, ?_, fun X Y hX e =>
    (congrArg (fun Y => 2 * (Y + Y ^ c₄)) e).trans_le ((le_abs_self _).trans (hc ⟨X, hX⟩))⟩
  exact (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 0 k₀)
    have aux_sym_8407 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 0 k₁)
    have aux_sym_6691 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 0 k₂)
    have aux_sym_5404 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 0 k₄)
    have aux_sym_9087 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 0 (le_refl R₀))
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 0) hR₀ ?_)
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible exact aux_sym_8407 _
      | with_reducible exact aux_sym_6691 _
      | with_reducible exact aux_sym_5404 _
      | with_reducible exact aux_sym_9087 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done))

end aux_sym_2832.aux_sym_7288.N
