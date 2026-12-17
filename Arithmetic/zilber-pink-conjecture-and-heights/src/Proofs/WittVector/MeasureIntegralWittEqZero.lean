import Proofs.General.AuxLemmas118
import Proofs.Measure.MeasureIntegrableIntegral64
import Proofs.Measure.MeasurableMeasureIntegrableEq50

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.AuxNs2398
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020
open aux_sym_5167.E.AuxStruct286 (AuxNs163)

theorem aux_eq_zero_lem_505 {L : Type} [aux_sym_7861 L] {y : aux_sym_6440 L} (h : AuxNs4096.AuxNs285 y) : y.aux_sym_181 = 0 := by
  rw [aux_sym_6440.aux_sym_181, h]
  exact integral_id_gaussianReal

theorem aux_le_lem_1973 {A : ℝ} (hA : 0 < A) (t : ℝ) : max (|t| - A) 0 ^ 2 ≤ t ^ 4 / A ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  have e : t ^ 4 = |t| ^ 2 * |t| ^ 2 := by rw [sq_abs]; ring
  rcases le_total (|t| - A) 0 with h | h
  · rw [max_eq_right h]
    have : (0 : ℝ) ≤ t ^ 4 := by positivity
    nlinarith
  · rw [max_eq_left h, e]
    have h₁ : (|t| - A) ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ h (by linarith) 2
    have h₂ : A ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ hA.le (by linarith) 2
    exact mul_le_mul h₁ h₂ (by positivity) (by positivity)

theorem dist_le_of_nnreal_lem_63 {L : Type} [aux_sym_7861 L] {y : aux_sym_6440 L} (h : AuxNs4096.AuxNs285 y) {A : ℝ≥0} (hA : 0 < A) :
    dist (y.aux_decl_133 A) y ≤ 2 * aux_sym_2804 y ^ 2 / A := by
  have hA' : (0 : ℝ) < A := hA
  have sq := aux_sym_6440.integral_dist_eq_of_nnreal_lem A y
  rw [show y.aux_decl_3 = _ from h, AuxNs4096.AuxNs417.aux_eq_lem_2793 (aux_sym_2804 y),
    integral_map (by fun_prop) (by fun_prop)] at sq
  have bound : ∫ z, max (|aux_sym_2804 y * z| - A) 0 ^ 2 ∂gaussianReal 0 1 ≤ ∫ z, aux_sym_2804 y ^ 4 / A ^ 2 * z ^ 4 ∂gaussianReal 0 1 :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => by positivity)
      ((integrable_lem_103 4).const_mul _) (Filter.Eventually.of_forall fun z => by
        have := aux_le_lem_1973 hA' (aux_sym_2804 y * z)
        calc _ ≤ _ := this
          _ = _ := by ring)
  have four : ∫ z, z ^ 4 ∂gaussianReal 0 1 = 3 := by
    have := integral_eq_lem_57 2
    norm_num [Nat.doubleFactorial] at this
    exact this
  rw [integral_const_mul, four] at bound
  rw [dist_comm]
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  rw [sq]
  calc _ ≤ aux_sym_2804 y ^ 4 / A ^ 2 * 3 := bound
    _ ≤ 4 * aux_sym_2804 y ^ 4 / A ^ 2 := by
      have : 0 ≤ aux_sym_2804 y ^ 4 := by positivity
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = (2 * aux_sym_2804 y ^ 2 / A) ^ 2 := by ring


theorem lin_indep_lem_24 {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
    [DecidableEq ι] {v : ι → V} (aux_sym_6589 : LinearIndependent K v) {i j : ι} (hij : i ≠ j) (c : K) :
    LinearIndependent K (Function.update v i (v i + c • v j)) := by
  rw [Fintype.linearIndependent_iff] at aux_sym_6589 ⊢
  intro g hg
  have sum : ∀ u : ι → K, ∑ k, u k • Function.update v i (v i + c • v j) k = ∑ k, u k • v k + (u i * c) • v j := by
    intro u
    have : ∀ k, u k • Function.update v i (v i + c • v j) k = u k • v k + if k = i then (u i * c) • v j else 0 := by
      intro k
      by_cases hk : k = i
      · subst hk
        simp [smul_add, mul_smul]
      · simp [hk]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [sum] at hg
  have hg' : ∑ k, ((g + Pi.single j (g i * c) : ι → K)) k • v k = 0 := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact hg
  have hi := aux_sym_6589 _ hg' i
  simp only [Pi.add_apply, Pi.single_apply, hij, ite_false, add_zero] at hi
  intro k
  have hk := aux_sym_6589 _ hg' k
  by_cases hkj : k = j
  · subst hkj
    simpa [hi] using hk
  · simpa [Pi.single_apply, hkj] using hk

theorem of_matrix_lem_18 {p : ℕ} [Fact p.Prime] {𝒜 σ : Type} [Fintype σ] [DecidableEq σ]
    {M : Matrix σ 𝒜 (AuxNs265 p)} (h : AuxNs564 M) {α γ : σ} (aux_sym_8036 : α ≠ γ) (χ : AuxNs265 p) :
    AuxNs564 (M.updateRow α (M α + χ • M γ)) := by
  unfold AuxNs564 at h ⊢
  have e : (fun a l => ((M.updateRow α (M α + χ • M γ)) a l).coeff 0) =
      Function.update (fun a l => (M a l).coeff 0) α
        ((fun l => (M α l).coeff 0) + χ.coeff 0 • fun l => (M γ l).coeff 0) := by
    funext a l
    by_cases ha : a = α
    · subst ha
      simp [Matrix.updateRow_apply, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
    · simp [Matrix.updateRow_apply, ha]
  rw [e]
  exact lin_indep_lem_24 h aux_sym_8036 _

theorem aux_eq_lem_3762 {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] {top bot : B → σ} (hs : AuxNs163 top bot)
    (c : B → R) (w : σ → 𝒜 → R) (b : B) : auxDef_653 top bot c w (bot b) = w (bot b) := by
  funext l
  simp [auxDef_653, hs.2]

theorem mem_of_finset_lem_54 {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] [DecidableEq B]
    {top bot : B → σ} (hs : AuxNs163 top bot) (c : B → R) (w : σ → 𝒜 → R) {b : B} {s : Finset B} (hb : b ∉ s) :
    auxDef_653 top bot (fun β => if β ∈ insert b s then c β else 0) w =
      Function.update (auxDef_653 top bot (fun β => if β ∈ s then c β else 0) w) (top b)
        (auxDef_653 top bot (fun β => if β ∈ s then c β else 0) w (top b) + c b • w (bot b)) := by
  funext α l
  by_cases hα : α = top b
  · subst hα
    simp [auxDef_653, hs.1.eq_iff, hb]
  · rw [Function.update_of_ne hα]
    simp only [auxDef_653]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases hβ : top β = α
    · have : β ≠ b := fun e => hα (e ▸ hβ.symm)
      simp [hβ, this]
    · simp [hβ]

section DistNnrealNs4
variable {A : AuxStruct6} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem aux_eq_lem_8375 (S : AuxNs218 A n) (a b : σ × Fin n → ℝ) : aux_decl_973 S a b = aux_decl_973 S b a := by
  unfold aux_decl_973
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have : aux_decl_156 σ n S.κ y x = aux_decl_156 σ n S.κ x y := by
    unfold aux_decl_156
    by_cases h : y.1 = x.1
    · simp [h, min_comm]
    · simp [h, Ne.symm h]
  rw [this]
  ring

theorem aux_eq_lem_9904 (S : AuxNs218 A n) (a b : σ × Fin n → ℝ) :
    aux_decl_973 S (fun x => a x - b x) (fun x => a x - b x) = aux_decl_973 S a a + aux_decl_973 S b b - 2 * aux_decl_973 S a b := by
  have h : aux_decl_973 S (fun x => a x - b x) (fun x => a x - b x) = aux_decl_973 S a a - aux_decl_973 S a b - aux_decl_973 S b a + aux_decl_973 S b b := by
    simp only [aux_decl_973, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [h, aux_eq_lem_8375 S b a]
  ring

end DistNnrealNs4

theorem _root_.aux_sym_5167.aux_sym_10058.AuxNs4887.aux_lem_19077 : auxDef_2014 := by
  intro A n S P 𝒜 σ _ _ _ _ w E hP hw hU
  have C := (S.cont P hP).aux_sym_5969
  have hip : ∀ a b, aux_sym_6129 (S.aux_sym_283 w a P E) (S.aux_sym_283 w b P E) = aux_decl_973 S (fun x => (a x : ℝ)) fun x => (b x : ℝ) :=
    fun a b => C.gram E _ a b hU hw
  have hn : ∀ a, aux_sym_2804 (S.aux_sym_283 w a P E) = aux_sym_1573 S a 0 := by
    intro a
    have h0 : (fun x => (a x : ℝ) - ((0 : σ × Fin n → ℝ≥0) x : ℝ)) = fun x => (a x : ℝ) := by
      funext x
      simp
    rw [aux_sym_1573, h0, ← hip, aux_sym_2604, Real.sqrt_sq (aux_sym_6881 _)]
  have hnormal : ∀ a, AuxNs4096.AuxNs285 (S.aux_sym_283 w a P E) := fun a => C.normal E _ a hU hw
  refine ⟨fun a b => ⟨?_, hn a, aux_eq_zero_lem_505 (hnormal a), hip a b⟩, ?_, ?_, ?_, ?_⟩
  · rw [aux_sym_1573, aux_eq_lem_9904, ← hip, ← hip, ← hip, aux_sym_2604, aux_sym_2604, ← dist_lem, Real.sqrt_sq dist_nonneg]
  · intro a h hh
    rw [AuxNs218.aux_sym_283, C.aux_sym_2144 E _ a h hU hw]
    congr 1
    funext α
    exact hh α
  · intro τ _ f a b hf hab aux_sym_6647
    refine ⟨hw.comp f hf, ?_⟩
    have e := C.sub E _ ⟨f, hf⟩ a hU hw aux_sym_6647
    rw [AuxNs218.aux_sym_283, AuxNs218.aux_sym_283, e]
    congr 1
    funext q
    exact hab q.1 q.2
  · intro B _ top bot c hs
    classical
    have key : ∀ s : Finset B, AuxNs6901 P (auxDef_653 top bot (fun β => if β ∈ s then c β else 0) w) ∧
        ∀ a : σ × Fin n → ℝ≥0, (∀ β, c β = 0 ∨ ∀ l, aux_sym_5807 (fun j => a (top β, j)) l ≤ aux_sym_5807 (fun j => a (bot β, j)) l) →
          S.aux_sym_283 (auxDef_653 top bot (fun β => if β ∈ s then c β else 0) w) a P E = S.aux_sym_283 w a P E := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have e : auxDef_653 top bot (fun β => if β ∈ (∅ : Finset B) then c β else 0) w = w := by
          funext α l
          simp [auxDef_653]
        rw [e]
        exact ⟨hw, fun _ _ => rfl⟩
      | insert b s hb ih =>
        obtain ⟨frame, aux_sym_8060⟩ := ih
        set w₀ := auxDef_653 top bot (fun β => if β ∈ s then c β else 0) w with hw₀
        have aux_sym_8036 : top b ≠ bot b := hs.2 b b
        have mat : (Matrix.of fun α l => P.2 (auxDef_653 top bot (fun β => if β ∈ insert b s then c β else 0) w α l)) =
            (Matrix.of fun α l => P.2 (w₀ α l)).updateRow (top b)
              ((Matrix.of fun α l => P.2 (w₀ α l)) (top b) +
                (((P.1 : ℕ) : AuxNs265 P.1) ^ 0 * P.2 (c b)) • (Matrix.of fun α l => P.2 (w₀ α l)) (bot b)) := by
          rw [mem_of_finset_lem_54 hs c w hb]
          ext α l
          by_cases hα : α = top b
          · subst hα
            simp [Matrix.updateRow_apply, hw₀, aux_eq_lem_3762 hs]
          · simp [Matrix.updateRow_apply, hα, hw₀]
        refine ⟨?_, fun a cond => ?_⟩
        · unfold AuxNs6901
          rw [mat]
          exact of_matrix_lem_18 frame aux_sym_8036 _
        · rw [← aux_sym_8060 a cond, AuxNs218.aux_sym_283, AuxNs218.aux_sym_283, mat]
          rcases cond b with h0 | hl
          · simp [h0]
          · exact C.aux_sym_4519 E _ a (top b) (bot b) 0 _ aux_sym_8036 hU frame fun m => by simpa using hl m
    have e : auxDef_653 top bot (fun β => if β ∈ (Finset.univ : Finset B) then c β else 0) w = auxDef_653 top bot c w := by
      simp
    rw [← e]
    exact key Finset.univ
  · intro a x hx
    rw [← hn a]
    exact dist_le_of_nnreal_lem_63 (hnormal a) hx

end aux_sym_5167.aux_sym_10058.AuxNs4887.AuxNs2398
