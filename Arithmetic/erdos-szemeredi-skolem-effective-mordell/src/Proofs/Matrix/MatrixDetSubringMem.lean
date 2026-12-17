import Proofs.MvPolynomial.MvpolyLinearMapSubring
import Proofs.Matrix.MatrixDetComplex5

namespace AuxNs4304

open AuxNs2092.K Matrix Complex aux_sym_5167.aux_sym_6953 AuxNs2315

open private finsuppDef_41 aux_le_lem_9545 complex_lem_120 from Proofs.Matrix.MatrixDetComplex5

variable {g M : ℕ} {O : Subring ℂ}

private theorem sum_mem_of_complex_finset_lem_2 {σ Λ : Type} [Fintype σ] {H : Set (σ → ℂ)} {c : Λ → ℂ} {n : Λ → σ →₀ ℕ}
    (hc : ∀ l, c l ∈ O) (hn : ∀ d, ∃ s : Finset Λ, ∀ l, n l = d → l ∈ s)
    (hs : ∀ ξ ∈ H, Summable fun l => c l * auxDef_10911 (n l) ξ) :
    (fun ξ => ∑' l, c l * auxDef_10911 (n l) ξ) ∈ subringComplexDef_9 O H := by
  choose s hmem using hn
  have hi : ∀ d, Function.Injective fun x : {l // n l = d} => (⟨x.1, hmem d x.1 x.2⟩ : s d) :=
    fun d x y h => Subtype.ext (congrArg (fun z : s d => z.1) h)
  have : ∀ d, Fintype {l // n l = d} := fun d => @Fintype.ofFinite _ (Finite.of_injective _ (hi d))
  refine ⟨fun d => ∑ x : {l // n l = d}, c x, fun d => sum_mem fun x _ => hc x.1, fun ξ hξ => ?_⟩
  refine ((Equiv.sigmaFiberEquiv n).hasSum_iff.2 (hs ξ hξ).hasSum).sigma fun d => ?_
  convert hasSum_fintype _ using 1
  change (∑ x : {l // n l = d}, c x) * _ = _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by simp [x.2]

private theorem aux_sym_757 (b : aux_sym_6119 (Fin g) M) (l : Fin g → ℤ) :
    ex ((fun i => 2 * (l i : ℂ) + (aux_sym_283 b).1 i) ⬝ᵥ aux_sym_822 (aux_sym_283 b).2) ^ (4 * M ^ 2) = 1 := by
  rw [ex, dotProduct, Finset.mul_sum, Complex.exp_sum, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun i _ => ?_
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
  rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I (2 * ((2 * l i * M + (b.1 i : ℕ)) * (b.2 i : ℕ)))]
  congr 1
  simp only [aux_sym_283, aux_sym_822]
  push_cast
  field_simp
  ring

variable (hO : ∀ z : ℂ, z ^ (4 * M ^ 2) = 1 → z ∈ O)

include hO

private theorem mem_of_complex_lem_101 (e : Bool) (b : aux_sym_6119 (Fin g) M) (t : auxDef_6132 g) {c : ℂ}
    (hw : ∀ x : Fin g → ℂ, (∀ i, M * x i ∈ O) → c * aux_sym_5662 e x t ∈ O) :
    (fun ξ => (if e then auxDef_10911 (finsuppDef_9 g M) ξ else 1) *
        (c * matrixComplexSumDef_10 e (complexDef_338 M ξ).1 (if e then (complexDef_338 M ξ).2 else 0) (aux_sym_283 b) t)) ∈
      subringComplexDef_9 O {ξ | aux_sym_4990 (complexDef_338 M ξ).1} := by
  let v : (Fin g → ℤ) → Fin g → ℤ := fun l i => M * l i + (b.1 i : ℕ)
  have aux_sym_6589 : ∀ l i, (M : ℂ) * aux_sym_4232 (aux_sym_283 b) l i = v l i := fun l i => by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp only [aux_sym_4232, aux_sym_283, v]
    push_cast
    field_simp
  have h_step_12338 : ∀ ξ l, c * aux_sym_5662 e (aux_sym_4232 (aux_sym_283 b) l) t *
      ex ((fun i => 2 * (l i : ℂ) + (aux_sym_283 b).1 i) ⬝ᵥ aux_sym_822 (aux_sym_283 b).2) *
        auxDef_10911 (finsuppDef_41 (if e then M else 0) (v l)) ξ =
      (if e then auxDef_10911 (finsuppDef_9 g M) ξ else 1) * (c * (aux_sym_5662 e (aux_sym_4232 (aux_sym_283 b) l) t *
        (ex (2 * (aux_sym_4232 (aux_sym_283 b) l ⬝ᵥ if e then (complexDef_338 M ξ).2 else 0)) *
          term (complexDef_338 M ξ).1 (aux_sym_283 b) l))) := fun ξ l => by
    rw [mul_assoc, ← complex_lem_120 e b (aux_sym_6589 l)]
    ring
  simp only [matrixComplexSumDef_10, ← tsum_mul_left, ← h_step_12338]
  refine sum_mem_of_complex_finset_lem_2 (fun l => ?_) (fun d => ?_) fun ξ hξ => ?_
  · exact mul_mem (hw _ fun i => aux_sym_6589 l i ▸ intCast_mem O _) (hO _ (aux_sym_757 b l))
  · obtain ⟨s, -, hl⟩ := finset_card_le_lem_83 b d.degree
    exact ⟨s, fun l e => hl l fun i => e ▸ aux_le_lem_9545 _ (v l) i⟩
  · simp only [h_step_12338]
    exact ((norm_of_complex_lem_15 hξ.2 e _ (aux_sym_283 b) t).of_norm.mul_left _).mul_left _

private theorem AuxNs3304.mem_of_complex_lem_35 (s : AuxNs3304 g M) (r : auxDef_1138 g M) (t : auxDef_6132 g) {c : ℂ}
    (hw : ∀ x : Fin g → ℂ, (∀ i, M * x i ∈ O) → c * aux_sym_5662 r.isRight x t ∈ O) :
    (fun ξ => (if r.isRight then auxDef_10911 (finsuppDef_9 g M) ξ else 1) * (c * s.aux_sym_6674 (complexDef_338 M ξ) r t)) ∈
      subringComplexDef_9 O {ξ | aux_sym_4990 (complexDef_338 M ξ).1} := by
  have h (b : aux_sym_6119 (Fin g) M) : s.phase r * complexDef_561 b ∈ O := mul_mem (hO _ (s.aux_sym_757 r))
    (hO _ (by rw [show 4 * M ^ 2 = 2 * M ^ 2 * 2 by ring, pow_mul, aux_eq_lem_14490, one_pow]))
  cases r with
  | inl b =>
    refine mem_of_complex_lem_109 (mul_mem (mem_of_complex_lem_172 (h (s.left b)))
      (mem_of_complex_lem_101 hO false (s.left b) t hw)) fun ξ hξ => ?_
    simp only [aux_sym_6674, Sum.map_inl, aux_eq_lem_1515 hξ, Pi.smul_apply, smul_eq_mul, Sum.isRight_inl, Bool.false_eq_true,
      ite_false, Pi.mul_apply]
    ring
  | inr b =>
    refine mem_of_complex_lem_109 (mul_mem (mem_of_complex_lem_172 (h (s.right b)))
      (mem_of_complex_lem_101 hO true (s.right b) t hw)) fun ξ hξ => ?_
    simp only [aux_sym_6674, Sum.map_inr, aux_eq_lem_3299 hξ, Pi.smul_apply, smul_eq_mul, Sum.isRight_inr, ite_true,
      Pi.mul_apply]
    ring

theorem AuxNs3304.aux_sym_1144 (s : AuxNs3304 g M) (r : auxDef_1138 g M) (e : Bool) :
    (fun ξ => (if r.isRight then auxDef_10911 (finsuppDef_9 g M) ξ else 1) *
      s.aux_sym_6674 (complexDef_338 M ξ) r (.inl (.inl e))) ∈ subringComplexDef_9 O {ξ | aux_sym_4990 (complexDef_338 M ξ).1} := by
  have key := s.mem_of_complex_lem_35 hO r (.inl (.inl e)) (c := 1) fun _ _ => by
    simp only [aux_sym_5662, one_mul]
    split_ifs
    exacts [one_mem _, zero_mem _]
  simpa only [one_mul] using key

private theorem AuxNs3304.aux_mem_lem_2476 (s : AuxNs3304 g M) (r : auxDef_1138 g M) (t : auxDef_6132 g) :
    (fun ξ => (if r.isRight then auxDef_10911 (finsuppDef_9 g M) ξ else 1) *
      (M ^ 2 * s.aux_sym_6674 (complexDef_338 M ξ) r t)) ∈ subringComplexDef_9 O {ξ | aux_sym_4990 (complexDef_338 M ξ).1} := by
  refine s.mem_of_complex_lem_35 hO r t fun x h => ?_
  rcases t with (e | j) | q <;> simp only [aux_sym_5662]
  · refine mul_mem (pow_mem (natCast_mem O M) 2) ?_
    split_ifs
    exacts [one_mem _, zero_mem _]
  · split_ifs
    · rw [sq, mul_assoc]
      exact mul_mem (natCast_mem O M) (h j)
    · exact mul_mem (pow_mem (natCast_mem O M) 2) (zero_mem _)
  · rw [sq, mul_mul_mul_comm]
    exact mul_mem (h _) (h _)

theorem AuxNs3304.det_lem_55 (s : AuxNs3304 g M) {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : ι → auxDef_1138 g M) (u : ι → auxDef_6132 g) :
    (fun ξ => auxDef_10911 (finsuppDef_9 g M) ξ ^ (4 * (Finset.univ.filter fun i => (f i).isRight).card) *
      ((M ^ (8 * Fintype.card ι) : ℕ) * (of fun i j => s.aux_sym_6674 (complexDef_338 M ξ) (f i) (u j)).det ^ 4)) ∈
        subringComplexDef_9 O {ξ | aux_sym_4990 (complexDef_338 M ξ).1} := by
  have aux_sym_6395 : (fun ξ => (of fun i j => (if (f i).isRight then auxDef_10911 (finsuppDef_9 g M) ξ else 1) *
      (M ^ 2 * s.aux_sym_6674 (complexDef_338 M ξ) (f i) (u j))).det) ∈ subringComplexDef_9 O {ξ | aux_sym_4990 (complexDef_338 M ξ).1} :=
    mem_of_complex_lem_109 (sum_mem (t := Finset.univ) fun (p : Equiv.Perm ι) _ => mul_mem
      (mem_of_complex_lem_172 (intCast_mem O (Equiv.Perm.sign p)))
      (prod_mem (t := Finset.univ) fun i _ => s.aux_mem_lem_2476 hO (f (p i)) (u i))) fun ξ _ => by
        simp only [det_apply', Finset.sum_apply, Pi.mul_apply, Finset.prod_apply, of_apply]
  refine mem_of_complex_lem_109 (pow_mem aux_sym_6395 4) fun ξ _ => ?_
  have e : (of fun i j => (M : ℂ) ^ 2 * s.aux_sym_6674 (complexDef_338 M ξ) (f i) (u j)) =
      (M : ℂ) ^ 2 • of fun i j => s.aux_sym_6674 (complexDef_338 M ξ) (f i) (u j) := rfl
  refine (congrArg (· ^ 4) (det_mul_column _ (of fun i j => (M : ℂ) ^ 2 * s.aux_sym_6674 (complexDef_338 M ξ) (f i) (u j)))).trans ?_
  rw [e, det_smul, Finset.prod_ite, Finset.prod_const_one, Finset.prod_const]
  push_cast
  ring

end AuxNs4304
