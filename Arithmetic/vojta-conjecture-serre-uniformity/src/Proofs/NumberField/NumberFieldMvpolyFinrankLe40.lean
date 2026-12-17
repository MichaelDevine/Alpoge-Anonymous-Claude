module
public import Proofs.MvPolynomial.MvpolyDetDerivLe
public import Proofs.NumberField.NumberFieldMvpolyMatrixEq23

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs5494
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.AuxNs416 aux_sym_5167.AuxNs890 Real
open aux_sym_5167.V.aux_sym_7037.AuxNs3435
open aux_sym_5167.AuxNs890.aux_sym_7242 (aux_sym_10705 aux_sym_6400 aux_lem_585 aeval_eq_lem_158)
open aux_sym_5167.aux_sym_6159.AuxNs2674 (aux_lem_19218 norm_log_eq_of_number_field_lem aux_le_lem_4823)

namespace AuxNs2674

theorem aux_lem_23 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs5212 a G) {g m n : ℕ} (hm : m ≤ g) (hn : n ≤ a) :
    g + m * (n * 1) ≤ G g := by
  have h₁ : g + m * (n * 1) ≤ (a + g + 2) * (a + g + 2) := by
    have h₀ := Nat.mul_le_mul hm hn
    have h₃ : (g + 1) * (a + 1) ≤ (a + g + 2) * (a + g + 2) := Nat.mul_le_mul (by omega) (by omega)
    rw [show (g + 1) * (a + 1) = g * a + g + a + 1 by ring] at h₃
    rw [mul_one]
    omega
  have h₂ : (a + g + 2) * (a + g + 2) ≤ (a + g + 2) ^ 4 := by
    rw [← pow_two]
    exact Nat.pow_le_pow_right (by omega) (by norm_num)
  exact h₁.trans (h₂.trans (hG.aux_sym_6938 g))

theorem aux_lem_27238 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs5212 a G) {g m k r : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} {f : Fin r → P.K} (hT : auxDef_11380 a P T) (hf : auxDef_12992 g P T m k f)
    (hD : aux_sym_8946.auxDef_5423 P T) (i : Fin r) : AuxNs6360 (G g) P.x (f i) := by
  obtain ⟨p, q, hp, hq, aux_sym_2439, hpq⟩ := hf.2.2 i
  have aux_sym_8200 : aux_sym_388 (P.n * 1) (∏ l, (X (T l) : MvPolynomial (Fin (P.M + 1)) ℤ)) := by
    have := prod_of_mvpoly_lem_2 Finset.univ (fun l => (X (T l) : MvPolynomial (Fin (P.M + 1)) ℤ))
      fun l _ => mvpoly_lem_226 (T l)
    rwa [Finset.card_univ, Fintype.card_fin] at this
  have hden := aux_lem_8754 hq (aux_lem_9332 aux_sym_8200 m)
  have hs : g + m * (P.n * 1) ≤ G g := aux_lem_23 hG (by have := hf.2.1; omega) hT.2.1
  have hx0 : ∏ l, P.x (T l) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => P.x_ne (T l)
  refine ⟨p, q * (∏ l, X (T l)) ^ m, aux_sym_6714 (hs.trans' (by omega)) hp, aux_sym_6714 hs hden, ?_, ?_⟩
  · simp only [map_mul, map_pow, map_prod, aeval_X]
    exact mul_ne_zero aux_sym_2439 (pow_ne_zero _ hx0)
  · simp only [map_mul, map_pow, map_prod, aeval_X]
    rw [← hpq, aux_lem_19218 hD, inv_pow, div_inv_eq_mul]
    ring

theorem aux_le_lem_2545 {a : ℕ} {G G' : ℕ → ℕ} (hS : AuxNs57 a G G') {g m k r M n : ℕ} (hr : m + k + r ≤ g)
    (hn : n ≤ a) (hM : M + 1 ≤ a) : r * G (G g) * (M + 1) + 2 * m * n ≤ G' g := by
  have hG := hS.1
  have up : ∀ {x i j}, x ≤ G^[i] g → i ≤ j → x ≤ a + G^[j] g := fun hx hij =>
    (hx.trans (hG.aux_le_lem_5421 hij le_rfl)).trans (Nat.le_add_left _ _)
  have hg : ∀ i, g ≤ G^[i] g := fun i => hG.aux_sym_582 i g
  have h1 : 2 ≤ G^[1] g := by have := hG.aux_sym_266 g; simp only [Function.iterate_one]; omega
  have a1 : 4 * (r * G^[2] g + r + G^[2] g + 1) ≤ G^[3] g :=
    hG.aux_le_lem_5683 (up ((by omega : r ≤ g).trans (hg 2)) le_rfl) (Nat.le_add_left _ _)
  have h_step_17768 : r * G^[2] g ≤ G^[3] g := by omega
  have a2 : 4 * (r * G^[2] g * (M + 1) + r * G^[2] g + (M + 1) + 1) ≤ G^[4] g :=
    hG.aux_le_lem_5683 (up h_step_17768 le_rfl) (by omega)
  have a2' : r * G^[2] g * (M + 1) ≤ G^[4] g := by omega
  have aux_sym_8407 : 4 * (2 * m + 2 + m + 1) ≤ G^[2] g :=
    hG.aux_le_lem_5683 (up h1 le_rfl) (up ((by omega : m ≤ g).trans (hg 1)) le_rfl)
  have h_step_50005 : 2 * m ≤ G^[2] g := by omega
  have aux_sym_6691 : 4 * (2 * m * n + 2 * m + n + 1) ≤ G^[4] g := hG.aux_le_lem_5683 (up h_step_50005 (by norm_num)) (by omega)
  have h_step_27774 : 2 * m * n ≤ G^[4] g := by omega
  have c1 : 4 * (r * G^[2] g * (M + 1) * (2 * m * n) + r * G^[2] g * (M + 1) + 2 * m * n + 1) ≤ G^[5] g :=
    hG.aux_le_lem_5683 (up a2' le_rfl) (up h_step_27774 le_rfl)
  have h_step_17152 : r * G^[2] g * (M + 1) + 2 * m * n ≤ G^[5] g := by omega
  exact h_step_17152.trans (hS.le (by norm_num) le_rfl)

end AuxNs2674

open AuxNs2674 in
theorem aux_lem_30217 : AuxNs5494.AuxNs2674 := by
  intro hPL a G G' hS g P T m k r f hT hf hD
  have hG := hS.1
  have hP := hf.1
  have aux_sym_6565 : ∀ j, j ≤ 99 → G^[j] g ≤ G' g := fun j hj => hS.le hj le_rfl
  have hg' : g ≤ G' g := by simpa using aux_sym_6565 0 (by norm_num)
  have h_step_35702 : G (G g) ≤ G' g := aux_sym_6565 2 (by norm_num)
  have h_step_47354 : g ≤ G g := by simpa using hG.aux_sym_582 1 g
  have law := hG.field P.K P.n (P.x ∘ T) hT.1 hT.2.1
  have hxE : ∀ b, aux_sym_9536 (G g) (P.x ∘ T) (P.x b) := fun b => aux_sym_10705 h_step_47354 (hP.2.2.1 b)
  have hcard : Fintype.card (Fin (P.M + 1)) ≤ (a + 2) ^ 2 := by
    rw [Fintype.card_fin]
    have := hT.2.2
    exact (by omega : P.M + 1 ≤ a + 2).trans (Nat.le_self_pow (by norm_num) _)
  have aux_sym_8683 : ∀ x, AuxNs6360 (G g) P.x x → aux_sym_9536 (G (G g)) (P.x ∘ T) x :=
    fun x hx => law.quot (G g) (Fin (P.M + 1)) P.x x hcard hxE hx
  have halg : ∀ i, aux_sym_9536 (G' g) (P.x ∘ T) (f i) :=
    fun i => aux_sym_10705 h_step_35702 (aux_sym_8683 _ (aux_lem_27238 hG hT hf hD i))
  refine ⟨halg, ?_⟩
  intro F _ _ z hz c
  have hc : ∀ w, c w = ∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l)))) :=
    fun w => rfl
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hxz : ∀ b, P.x b ∈ z.A := fun b => hz _ (aux_sym_10705 hg' (hP.2.2.1 b))
  have h_step_32359 : z.val 1 = 1 := by rw [aux_sym_6400 z z.A.one_mem]; exact map_one z.φ
  have hy0 : z.val (P.x 0) = 1 := by rw [P.x_zero, h_step_32359]
  have aux_sym_3753 : aux_sym_388 (G g) (1 : MvPolynomial (Fin (P.M + 1)) ℤ) := by
    have := mvpoly_lem_66 (σ := Fin (P.M + 1)) (g := G g) (m := 1) (by simpa using Nat.one_le_two_pow)
    simpa using this
  have hquot : ∀ i, AuxNs6360 (G g) (fun l => z.val (P.x l)) (z.val (f i)) := by
    intro i
    obtain ⟨p, q, hp, hq, aux_sym_2439, hpq⟩ := aux_lem_27238 hG hT hf hD i
    obtain ⟨h_step_290, hqv⟩ := aeval_eq_lem_158 z P.x hxz q
    obtain ⟨-, h_step_40064⟩ := aeval_eq_lem_158 z P.x hxz p
    have hinv : AuxNs6360 (G g) P.x (aeval P.x q)⁻¹ :=
      ⟨1, q, aux_sym_3753, hq, aux_sym_2439, by rw [map_one, mul_inv_cancel₀ aux_sym_2439]⟩
    have h_step_55331 : (aeval P.x q)⁻¹ ∈ z.A := hz _ (aux_sym_10705 h_step_35702 (aux_sym_8683 _ hinv))
    have hfA : f i ∈ z.A := hz _ (halg i)
    have aux_sym_8036 : z.val (aeval P.x q) ≠ 0 := by
      intro h0
      have := aux_lem_585 z h_step_290 h_step_55331
      rw [mul_inv_cancel₀ aux_sym_2439, h_step_32359, h0, zero_mul] at this
      exact one_ne_zero this
    refine ⟨p, q, hp, hq, by rwa [← hqv], ?_⟩
    rw [← hqv, ← h_step_40064, ← aux_lem_585 z h_step_290 hfA, hpq]
  set H := logHeight (z.val ∘ P.x)
  have hH : 0 ≤ H := logHeight_nonneg _
  have hx1 : ∀ l, logHeight₁ (z.val (P.x l)) ≤ H := fun l => aux_le_lem_4823 (z.val ∘ P.x) hy0 l
  set d : ℝ := ((finrank ℚ F : ℕ) : ℝ) with h_step_14440
  set A : ℝ := ((G (G g) : ℕ) : ℝ) with h_step_53407
  have hA : 0 ≤ A := Nat.cast_nonneg _
  have hf1 : ∀ i, logHeight₁ (z.val (f i)) ≤ A * (P.M + 1) * (d + H) := by
    intro i
    have h := hG.height (G g) F (Fin (P.M + 1)) (fun l => z.val (P.x l)) (z.val (f i)) (hquot i)
    simp only [show ∀ y : F, ht y = logHeight₁ y / finrank ℚ F from fun _ => rfl] at h
    rw [← h_step_14440, ← h_step_53407] at h
    have hsum : (∑ l, logHeight₁ (z.val (P.x l)) / d) * d ≤ (P.M + 1) * H := by
      rw [← Finset.sum_div, div_mul_cancel₀ _ hd.ne']
      calc ∑ l, logHeight₁ (z.val (P.x l)) ≤ ∑ _l : Fin (P.M + 1), H := Finset.sum_le_sum fun l _ => hx1 l
        _ = (P.M + 1) * H := by simp
    have h2 := mul_le_mul_of_nonneg_left h hd.le
    rw [mul_div_cancel₀ _ hd.ne'] at h2
    have h3 := mul_le_mul_of_nonneg_left hsum hA
    have hM : (1 : ℝ) ≤ P.M + 1 := by linarith [(Nat.cast_nonneg P.M : (0 : ℝ) ≤ P.M)]
    have h4 := mul_le_mul_of_nonneg_left hM (mul_nonneg hA hd.le)
    nlinarith
  have h_step_34942 := fun i => norm_log_eq_of_number_field_lem hPL (z.val (f i))
  have h_step_18414 := fun l => norm_log_eq_of_number_field_lem hPL (z.val (P.x (T l)))
  let S : Set (aux_sym_9762 F) := (⋃ i, Function.support fun w : aux_sym_9762 F => log⁺ (w.norm (z.val (f i)))) ∪
    ⋃ l, Function.support fun w : aux_sym_9762 F => log⁺ (w.norm (z.val (P.x (T l))))
  have h_step_39743 : S.Finite := (Set.finite_iUnion fun i => (h_step_34942 i).1).union (Set.finite_iUnion fun l => (h_step_18414 l).1)
  have h_step_13127 : Function.support c ⊆ S := by
    intro w hw
    by_contra h_step_53232
    apply hw
    simp only [S, Set.mem_union, Set.mem_iUnion, Function.mem_support, not_or, not_exists, not_not] at h_step_53232
    rw [hc w]
    simp [h_step_53232.1, h_step_53232.2]
  refine ⟨h_step_39743.subset h_step_13127, ?_⟩
  have h_step_24276 : ∀ i, (Function.support fun w : aux_sym_9762 F => log⁺ (w.norm (z.val (f i)))) ⊆ ↑h_step_39743.toFinset := by
    intro i; rw [Set.Finite.coe_toFinset]
    intro w hw; exact Or.inl (Set.mem_iUnion.mpr ⟨i, hw⟩)
  have h_step_15048 : ∀ l, (Function.support fun w : aux_sym_9762 F => log⁺ (w.norm (z.val (P.x (T l))))) ⊆ ↑h_step_39743.toFinset := by
    intro l; rw [Set.Finite.coe_toFinset]
    intro w hw; exact Or.inr (Set.mem_iUnion.mpr ⟨l, hw⟩)
  have h_step_18985 : Function.support c ⊆ ↑h_step_39743.toFinset := by rw [Set.Finite.coe_toFinset]; exact h_step_13127
  have s1 : ∑ w ∈ h_step_39743.toFinset, ∑ i, log⁺ (w.norm (z.val (f i))) = ∑ i, logHeight₁ (z.val (f i)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [← (h_step_34942 i).2, finsum_eq_sum_of_support_subset _ (h_step_24276 i)]
  have s2 : ∑ w ∈ h_step_39743.toFinset, ∑ l, log⁺ (w.norm (z.val (P.x (T l)))) =
      ∑ l, logHeight₁ (z.val (P.x (T l))) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => by rw [← (h_step_18414 l).2, finsum_eq_sum_of_support_subset _ (h_step_15048 l)]
  have hsplit : ∑ᶠ w, c w = ∑ i, logHeight₁ (z.val (f i)) + 2 * m * ∑ l, logHeight₁ (z.val (P.x (T l))) := by
    rw [finsum_eq_sum_of_support_subset c h_step_18985, ← s1, ← s2, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hsplit]
  have hF : ∑ i, logHeight₁ (z.val (f i)) ≤ r * (A * (P.M + 1) * (d + H)) := by
    calc ∑ i, logHeight₁ (z.val (f i)) ≤ ∑ _i : Fin r, A * (P.M + 1) * (d + H) := Finset.sum_le_sum fun i _ => hf1 i
      _ = r * (A * (P.M + 1) * (d + H)) := by simp
  have hX : ∑ l, logHeight₁ (z.val (P.x (T l))) ≤ P.n * H := by
    calc ∑ l, logHeight₁ (z.val (P.x (T l))) ≤ ∑ _l : Fin P.n, H := Finset.sum_le_sum fun l _ => hx1 (T l)
      _ = P.n * H := by simp
  have h_step_9951 : r * G (G g) * (P.M + 1) + 2 * m * P.n ≤ G' g := aux_le_lem_2545 hS hf.2.1 hT.2.1 hT.2.2
  have hC : (r : ℝ) * A * (P.M + 1) + 2 * m * P.n ≤ G' g := by rw [h_step_53407]; exact_mod_cast h_step_9951
  have h_step_39596 : 0 ≤ d + H := by linarith
  have hm0 : (0 : ℝ) ≤ 2 * m := by positivity
  have aux_sym_1930 : (0 : ℝ) ≤ 2 * m * P.n := by positivity
  calc (∑ i, logHeight₁ (z.val (f i)) + 2 * m * ∑ l, logHeight₁ (z.val (P.x (T l))))
      ≤ r * (A * (P.M + 1) * (d + H)) + 2 * m * (P.n * H) := add_le_add hF (mul_le_mul_of_nonneg_left hX hm0)
    _ ≤ ((r : ℝ) * A * (P.M + 1) + 2 * m * P.n) * (d + H) := by nlinarith [mul_nonneg aux_sym_1930 hd.le]
    _ ≤ G' g * (d + H) := mul_le_mul_of_nonneg_right hC h_step_39596

end aux_sym_5167.AuxNs5494
