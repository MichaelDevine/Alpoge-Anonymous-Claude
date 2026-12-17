module
public import Proofs.NumberField.NumberFieldPlaceMvpoly87
public import Proofs.NumberField.NumberFieldMvpolyLog6
public import Proofs.MvPolynomial.MvpolyPolyMatrix117

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6159
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.AuxNs416 aux_sym_5167.AuxNs890 Real
open aux_sym_5167.V.aux_sym_7037.AuxNs3435
open aux_sym_5167.AuxNs890.aux_sym_7242 (aux_sym_10705 aux_sym_3880 aux_sym_6400 aux_lem_585 aeval_eq_lem_158 aux_le_lem_2123
  aux_le_lem_5421 aux_le_lem_5683)

namespace AuxNs2674

theorem aux_lem_19218 {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hD : aux_sym_8946.auxDef_5423 P T) :
    P.aux_sym_10671 (P.x ∘ T) = (∏ l, P.x (T l))⁻¹ := by
  have h : (Matrix.of fun i j => P.aux_sym_1508 j ((P.x ∘ T) i) / (P.x ∘ T) i) =
      Matrix.diagonal fun i => (P.x (T i))⁻¹ := by
    ext i j
    simp only [Matrix.of_apply, Function.comp_apply, hD i j, Matrix.diagonal_apply]
    split_ifs <;> simp
  rw [Pair.aux_sym_10671, h, Matrix.det_diagonal, Finset.prod_inv_distrib]

theorem aux_sym_9024 {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hP : auxDef_4018 g P T) : P.n ≤ P.M + 1 := by
  have hinj : Function.Injective T := hP.2.1.injective.of_comp
  simpa using Fintype.card_le_of_injective T hinj

theorem aux_lem_23 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {g m n : ℕ} (hm : m ≤ g) (hn : n ≤ g + 1) : g + m * (n * 1) ≤ G g := by
  have h1 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 := hG.2 g
  have h3 : m * (n * 1) ≤ g * (g + 1) := by rw [mul_one]; exact Nat.mul_le_mul hm hn
  nlinarith

theorem aux_lem_27238 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {g m k N : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    {f : Fin N → P.K} (hf : auxDef_12992 g P T m k f) (hD : aux_sym_8946.auxDef_5423 P T) (i : Fin N) :
    AuxNs6360 (G g) P.x (f i) := by
  obtain ⟨a, b, ha, hb, aux_sym_989, hab⟩ := hf.2.2 i
  have aux_sym_8200 : aux_sym_388 (P.n * 1) (∏ l, (X (T l) : MvPolynomial (Fin (P.M + 1)) ℤ)) := by
    have := prod_of_mvpoly_lem_2 Finset.univ (fun l => (X (T l) : MvPolynomial (Fin (P.M + 1)) ℤ))
      fun l _ => mvpoly_lem_226 (T l)
    rwa [Finset.card_univ, Fintype.card_fin] at this
  have hden := aux_lem_8754 hb (aux_lem_9332 aux_sym_8200 m)
  have hs : g + m * (P.n * 1) ≤ G g := aux_lem_23 hG (by have := hf.2.1; omega)
    (by have := aux_sym_9024 hf.1; have := hf.1.1; omega)
  have hx0 : ∏ l, P.x (T l) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => P.x_ne (T l)
  refine ⟨a, b * (∏ l, X (T l)) ^ m, aux_sym_6714 (hs.trans' (by omega)) ha, aux_sym_6714 hs hden, ?_, ?_⟩
  · simp only [map_mul, map_pow, map_prod, aeval_X]
    exact mul_ne_zero aux_sym_989 (pow_ne_zero _ hx0)
  · simp only [map_mul, map_pow, map_prod, aeval_X]
    rw [← hab, aux_lem_19218 hD, inv_pow, div_inv_eq_mul]
    ring

theorem norm_log_eq_of_number_field_lem (hPL : AuxNs1230) {F : Type} [Field F] [NumberField F] (a : F) :
    (Function.support fun w : aux_sym_9762 F => log⁺ (w.norm a)).Finite ∧
      ∑ᶠ w : aux_sym_9762 F, log⁺ (w.norm a) = logHeight₁ a := by
  obtain ⟨hn, -, aux_sym_8200, -, h_step_43670⟩ := hPL F
  have h1 : ∀ w : aux_sym_9762 F, w.norm 1 = 1 := by
    intro w; cases w <;> simp [aux_sym_9762.norm]
  refine ⟨?_, ?_⟩
  · by_cases ha : a = 0
    · subst ha
      convert Set.finite_empty
      ext w
      simp [((hn w 0 0).2.2.2.1).mpr rfl]
    · refine (aux_sym_8200 a ha).1.subset fun w hw => ?_
      intro h
      exact hw (by simp [show w.norm a = 1 from h])
  · have aux_sym_8036 : (![a, 1] : Fin 2 → F) ≠ 0 := fun h => one_ne_zero (congrFun h 1)
    rw [logHeight₁_eq_logHeight, h_step_43670 (Fin 2) ![a, 1] aux_sym_8036]
    refine finsum_congr fun w => ?_
    have hsup : (⨆ i : Fin 2, w.norm (![a, 1] i)) = max 1 (w.norm a) := by
      apply le_antisymm
      · exact ciSup_le fun i => by fin_cases i <;> simp [h1]
      · exact max_le (Finite.le_ciSup_of_le 1 (by simp [h1])) (Finite.le_ciSup_of_le 0 (by simp))
    rw [hsup, posLog_eq_log_max_one ((hn w a a).2.2.1)]

theorem aux_le_lem_4823 {F : Type} [Field F] [NumberField F] {M : ℕ} (y : Fin (M + 1) → F) (hy : y 0 = 1)
    (l : Fin (M + 1)) : logHeight₁ (y l) ≤ logHeight y := by
  have h : (![y l, 1] : Fin 2 → F) = y ∘ ![l, 0] := by
    ext i; fin_cases i <;> simp [hy]
  rw [logHeight₁_eq_logHeight, h]
  exact logHeight_comp_le _ _

end AuxNs2674

open AuxNs2674 in
theorem aux_lem_30217 : AuxNs2674 := by
  intro hPL G G' hL hS hQ g P T m k N f hf hD
  have hG := hL.1
  have hP := hf.1
  have aux_sym_6565 : ∀ j, j ≤ 99 → G^[j] g ≤ G' g := fun j hj => (aux_le_lem_5421 hG hj g).trans (hL.2 g)
  have hg' : g ≤ G' g := by simpa using aux_sym_6565 0 (by norm_num)
  have h_step_35702 : G (G g) ≤ G' g := by simpa using aux_sym_6565 2 (by norm_num)
  have h_step_47354 : g ≤ G g := (Nat.le_add_right g 2).trans (aux_le_lem_2123 hG g)
  let E : AuxNs1828 := ⟨P.K, Fin P.n, P.x ∘ T, hP.2.1⟩
  have hxE : ∀ b, aux_sym_9536 (G g) (P.x ∘ T) (P.x b) := fun b => aux_sym_10705 h_step_47354 (hP.2.2.1 b)
  have aux_sym_8683 : ∀ x, AuxNs6360 (G g) P.x x → aux_sym_9536 (G (G g)) (P.x ∘ T) x :=
    fun x hx => (hS.2.1 E (G g) (Fin (P.M + 1))).1 P.x x hxE hx
  have halg : ∀ i, aux_sym_9536 (G' g) (P.x ∘ T) (f i) :=
    fun i => aux_sym_10705 h_step_35702 (aux_sym_8683 _ (aux_lem_27238 hG hf hD i))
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
    obtain ⟨a, b, ha, hb, aux_sym_989, hab⟩ := aux_lem_27238 hG hf hD i
    obtain ⟨h_step_11398, hbv⟩ := aeval_eq_lem_158 z P.x hxz b
    obtain ⟨-, hav⟩ := aeval_eq_lem_158 z P.x hxz a
    have hinv : AuxNs6360 (G g) P.x (aeval P.x b)⁻¹ :=
      ⟨1, b, aux_sym_3753, hb, aux_sym_989, by rw [map_one, mul_inv_cancel₀ aux_sym_989]⟩
    have h_step_55331 : (aeval P.x b)⁻¹ ∈ z.A := hz _ (aux_sym_10705 h_step_35702 (aux_sym_8683 _ hinv))
    have hfA : f i ∈ z.A := hz _ (halg i)
    have aux_sym_8036 : z.val (aeval P.x b) ≠ 0 := by
      intro h0
      have := aux_lem_585 z h_step_11398 h_step_55331
      rw [mul_inv_cancel₀ aux_sym_989, h_step_32359, h0, zero_mul] at this
      exact one_ne_zero this
    refine ⟨a, b, ha, hb, by rwa [← hbv], ?_⟩
    rw [← hbv, ← hav, ← aux_lem_585 z h_step_11398 hfA, hab]
  set H := logHeight (z.val ∘ P.x)
  have hH : 0 ≤ H := logHeight_nonneg _
  have hx1 : ∀ l, logHeight₁ (z.val (P.x l)) ≤ H := fun l => aux_le_lem_4823 (z.val ∘ P.x) hy0 l
  set d : ℝ := ((finrank ℚ F : ℕ) : ℝ) with h_step_14440
  set A : ℝ := ((G (G g) : ℕ) : ℝ) with h_step_53407
  have hA : 0 ≤ A := Nat.cast_nonneg _
  have hf1 : ∀ i, logHeight₁ (z.val (f i)) ≤ A * (P.M + 1) * (d + H) := by
    intro i
    have h := hQ (G g) F (Fin (P.M + 1)) (fun l => z.val (P.x l)) (z.val (f i)) (hquot i)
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
  have hF : ∑ i, logHeight₁ (z.val (f i)) ≤ N * (A * (P.M + 1) * (d + H)) := by
    calc ∑ i, logHeight₁ (z.val (f i)) ≤ ∑ _i : Fin N, A * (P.M + 1) * (d + H) := Finset.sum_le_sum fun i _ => hf1 i
      _ = N * (A * (P.M + 1) * (d + H)) := by simp
  have hX : ∑ l, logHeight₁ (z.val (P.x (T l))) ≤ P.n * H := by
    calc ∑ l, logHeight₁ (z.val (P.x (T l))) ≤ ∑ _l : Fin P.n, H := Finset.sum_le_sum fun l _ => hx1 (T l)
      _ = P.n * H := by simp
  have hn := aux_sym_9024 hP
  have hM : P.M ≤ g := by have := hP.1; omega
  have hN : m + k + N ≤ g := hf.2.1
  have h2 : ∀ x, x ≤ g + 2 → x ≤ G^[2] g := fun x hx =>
    hx.trans ((aux_le_lem_2123 hG g).trans (aux_le_lem_5421 hG (by norm_num : 1 ≤ 2) g))
  have hA2 : G (G g) ≤ G^[2] g := le_of_eq rfl
  have a1 := (aux_le_lem_5683 hG (h2 N (by omega)) hA2).2
  have a2 := (aux_le_lem_5683 hG a1 ((h2 (P.M + 1) (by omega)).trans (aux_le_lem_5421 hG (by norm_num) g))).2
  have aux_sym_8407 := (aux_le_lem_5683 hG (h2 2 (by omega)) (h2 m (by omega))).2
  have aux_sym_6691 := (aux_le_lem_5683 hG aux_sym_8407 ((h2 P.n (by omega)).trans (aux_le_lem_5421 hG (by norm_num) g))).2
  have c1 := (aux_le_lem_5683 hG a2 aux_sym_6691).1
  have h_step_9951 : N * G (G g) * (P.M + 1) + 2 * m * P.n ≤ G' g := c1.trans (aux_sym_6565 5 (by norm_num))
  have hC : (N : ℝ) * A * (P.M + 1) + 2 * m * P.n ≤ G' g := by rw [h_step_53407]; exact_mod_cast h_step_9951
  have h_step_39596 : 0 ≤ d + H := by linarith
  have hm0 : (0 : ℝ) ≤ 2 * m := by positivity
  have aux_sym_1930 : (0 : ℝ) ≤ 2 * m * P.n := by positivity
  calc (∑ i, logHeight₁ (z.val (f i)) + 2 * m * ∑ l, logHeight₁ (z.val (P.x (T l))))
      ≤ N * (A * (P.M + 1) * (d + H)) + 2 * m * (P.n * H) := add_le_add hF (mul_le_mul_of_nonneg_left hX hm0)
    _ ≤ ((N : ℝ) * A * (P.M + 1) + 2 * m * P.n) * (d + H) := by nlinarith [mul_nonneg aux_sym_1930 hd.le]
    _ ≤ G' g * (d + H) := mul_le_mul_of_nonneg_right hC h_step_39596

end aux_sym_5167.aux_sym_6159
