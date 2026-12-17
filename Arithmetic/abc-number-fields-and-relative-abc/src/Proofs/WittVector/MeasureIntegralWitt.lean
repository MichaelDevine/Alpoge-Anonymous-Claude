import Proofs.NumberField.NumberFieldPlaceFinrank67
import Proofs.Measure.MeasureIntegrableIntegral8
import Proofs.Measure.MeasureIntegralTendstoEq3

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020

namespace AuxNs3897

variable {p : ℕ} [Fact p.Prime]

theorem of_matrix_lem_276 {𝒜 σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (s : AuxNs265 p) {M : Matrix σ 𝒜 (AuxNs265 p)}
    (hM : AuxNs564 M) :
    AuxNs564 (matrixDef_287 top bot s M) := by
  have hsep : ∀ β β', bot β' ≠ top β := fun β β' h => Sum.inl_ne_inr (hinj h.symm)
  unfold AuxNs564 at hM ⊢
  rw [Fintype.linearIndependent_iff] at hM ⊢
  intro g hg
  set s₀ := s.coeff 0
  set g' : σ → aux_sym_1256.aux_sym_7932 p := fun γ => g γ + ∑ β, if bot β =
      γ then g (top β) * s₀ else 0 with hg'
  have key : ∑ γ, g' γ • (fun l => (M γ l).coeff 0) = 0 := by
    rw [← hg]
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matrixDef_287, hg']
    simp only [← WittVector.constantCoeff_apply, map_add, map_sum,
        apply_ite WittVector.constantCoeff, map_mul,
      map_zero]
    simp only [WittVector.constantCoeff_apply, add_mul, mul_add, Finset.sum_add_distrib,
        Finset.sum_mul, Finset.mul_sum,
      mul_ite, ite_mul, mul_zero, zero_mul]
    congr 1
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [s₀]
    ring
  have h0 := hM g' key
  have htop : ∀ β, g (top β) = 0 := fun β => by
    have := h0 (top β)
    simpa [hg', hsep β] using this
  intro γ
  have := h0 γ
  simpa [hg', htop] using this

theorem matrix_of_ring_hom_lem {R 𝒜 σ B : Type} [CommRing R] [Fintype 𝒜] [Fintype B] [DecidableEq σ]
    (f : R →+* AuxNs265 p)
    (top bot : B → σ) (c : R) (w : σ → 𝒜 → R) :
    (Matrix.of fun α l => f (auxDef_653 top bot (fun _ => c) w α l)) =
      matrixDef_287 top bot (f c) (Matrix.of fun α l => f (w α l)) := by
  ext α l
  simp [auxDef_653, matrixDef_287, map_add, map_sum, apply_ite f, map_mul]

end AuxNs3897

theorem aux_lem_20884 : auxDef_4670 := by
  intro h_step_49001 h_step_39162 h_step_21885 A n S 𝒜 σ _ _ _ _ B _ Z w a top bot k R H N z C s e p m X T μ hinj hint hμ
      hsN hH hX hT hrep
  refine (h_step_49001 S).mono ((h_step_49001 S).and hrep (h_step_21885 S C s X T hsN hH hX hT)) le_rfl ?_
  rintro P hP ⟨⟨hfr, aux_sym_6589⟩, h_step_52344, hunit, h_step_23599⟩
  have h_step_39588 : AuxNs564 (matrixDef_287 top bot (P.2 s) (Matrix.of fun α l => P.2 (w α l))) :=
    AuxNs3897.of_matrix_lem_276 hinj _ hfr
  have h_step_28823 : AuxNs6901 P (auxDef_653 top bot (fun _ => s) w) := by
    unfold AuxNs6901
    rw [AuxNs3897.matrix_of_ring_hom_lem]
    exact h_step_39588
  refine ⟨h_step_28823, fun E hE => ?_⟩
  have hU := hE.1
  have cont := S.cont P hP
  set M : Matrix σ 𝒜 (AuxNs265 P.1) := Matrix.of fun α l => P.2 (w α l) with hM
  set y : Fin k → (A.aux_sym_81 P).M.F := fun v =>
      S.ξ P.1 E (matrixDef_287 top bot ((N v : ℤ) : AuxNs265 P.1) M) a with h_step_54288
  set Y := S.ξ P.1 E (matrixDef_287 top bot (P.2 s) M) a with h_step_26718
  have hy : ∀ v, S.aux_sym_283 (auxDef_653 top bot (fun _ => (N v : A.AuxStruct4)) w) a P E = y v := fun v => by
    simp only [h_step_54288, AuxNs218.aux_sym_283, AuxNs3897.matrix_of_ring_hom_lem, map_intCast, hM]
  have hY : S.aux_sym_283 (auxDef_653 top bot (fun _ => s) w) a P E = Y := by
    simp only [h_step_26718, AuxNs218.aux_sym_283, AuxNs3897.matrix_of_ring_hom_lem, hM]
  have h_step_13760 : S.aux_sym_283 (auxDef_653 top bot (fun _ => s) w) ((k : ℝ≥0) • a) P E = (k : ℝ≥0) • Y := by
    simp only [h_step_26718, AuxNs218.aux_sym_283, AuxNs3897.matrix_of_ring_hom_lem, hM]
    exact cont.aux_sym_5969.smul _ _ _ _ hU h_step_39588
  set r := aux_sym_1573 S a 0 with h_step_7004
  have h_step_55190 : aux_sym_2804 Y = r := hY ▸ ((h_step_39162 S P _ E hP h_step_28823 hU).metric a a).2.1
  have hny : ∀ v, aux_sym_2804 (y v) = r := fun v => hy v ▸ ((h_step_39162 S P _ E hP (aux_sym_6589 v).1 hU).metric a a).2.1
  have aux_sym_1930 : aux_sym_2804 (S.ξ P.1 E M a) = r := ((h_step_39162 S P w E hP hfr hU).metric a a).2.1
  have hu : ∀ v, dist (A.auxDef_6224 P (z v)) (y v) ≤ e := fun v => hy v ▸ (aux_sym_6589 v).2 E hE
  have h_step_36340 : Function.Injective fun v => algHomZmodDef_7 (N v : ZMod P.1) :=
      AuxNs4032.aux_injective_lem_13.comp h_step_52344
  have aux_sym_10973 := (dist_sum_le_lem_23 (A.aux_sym_81 P).mass P.1 h_step_36340 (fun v => A.auxDef_6224 P (z v)) y (auxDef_5373 (P.2 s))).1
  have aux_sym_10473 := (dist_sum_le_lem_23 (A.aux_sym_81 P).mass P.1 h_step_36340 y y (auxDef_5373 (P.2 s))).2
  set h := aux_decl_254 P.1 (fun v => algHomZmodDef_7 (N v : ZMod P.1)) y (auxDef_5373 (P.2 s)) with hh
  have h_step_25907 := cont.aux_sym_5632 E M a top bot k N y (P.2 s) hU hfr hinj hint h_step_52344 hunit
  have hd : ∀ v, dist (y v) (S.ξ P.1 E (matrixDef_287 top bot (N v : AuxNs265 P.1) M) a) = 0 :=
      fun v => dist_self _
  simp only [hd, sub_zero, aux_sym_1930, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h_step_25907
  have hip : k * r ^ 2 - μ ≤ aux_sym_6129 h Y := by nlinarith
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have h_step_13461 : aux_sym_2804 h ≤ k * r := aux_sym_10473.trans_eq (by simp [hny])
  have h_step_54295 : dist h ((k : ℝ≥0) • Y) ≤ √(2 * k * μ) := by
    apply Real.le_sqrt_of_sq_le
    rw [aux_sym_10020.dist_lem, aux_sym_10020.aux_eq_lem_14871, aux_sym_10020.eq_of_nnreal_lem_359, h_step_55190, NNReal.coe_natCast]
    have := pow_le_pow_left₀ (aux_sym_6881 h) h_step_13461 2
    nlinarith
  have hsum : ∑ v, dist (A.auxDef_6224 P (z v)) (y v) ≤ k * e :=
    (Finset.sum_le_sum fun v _ => hu v).trans_eq (by simp)
  rw [h_step_13760]
  calc dist (A.auxDef_6224 P (C.aux_sym_347 s)) ((k : ℝ≥0) • Y)
      ≤ dist (A.auxDef_6224 P (C.aux_sym_347 s)) (aux_decl_254 P.1 (fun v => algHomZmodDef_7 (N v : ZMod P.1)) (fun v => A.auxDef_6224 P (z v))
          (auxDef_5373 (P.2 s))) +
        dist (aux_decl_254 P.1 (fun v => algHomZmodDef_7 (N v : ZMod P.1)) (fun v => A.auxDef_6224 P (z v))
            (auxDef_5373 (P.2 s))) h +
        dist h ((k : ℝ≥0) • Y) := dist_triangle4 _ _ _ _
    _ ≤ k * e + √(4 * (k * R) * S.η) + √(2 * k * μ) := by linarith

end aux_sym_5167.aux_sym_10058.AuxNs4887

end

end

section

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

theorem dist_le_of_nnreal_lem_63 {L : Type} [aux_sym_7861 L] {y : aux_sym_6440 L} (h : AuxNs4096.AuxNs285 y) {A : ℝ≥0}
    (hA : 0 < A) :
    dist (y.aux_decl_133 A) y ≤ 2 * aux_sym_2804 y ^ 2 / A := by
  have hA' : (0 : ℝ) < A := hA
  have sq := aux_sym_6440.integral_dist_eq_of_nnreal_lem A y
  rw [show y.aux_decl_3 = _ from h, AuxNs4096.AuxNs417.aux_eq_lem_2793 (aux_sym_2804 y),
    integral_map (by fun_prop) (by fun_prop)] at sq
  have bound : ∫ z, max (|aux_sym_2804 y * z| - A) 0 ^ 2 ∂gaussianReal 0 1 ≤ ∫ z,
      aux_sym_2804 y ^ 4 / A ^ 2 * z ^ 4 ∂gaussianReal 0 1 :=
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

theorem lin_indep_lem_24 {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Fintype ι]
    [DecidableEq ι] {v : ι → V} (aux_sym_6589 : LinearIndependent K v) {i j : ι} (hij : i ≠ j) (c : K) :
    LinearIndependent K (Function.update v i (v i + c • v j)) := by
  rw [Fintype.linearIndependent_iff] at aux_sym_6589 ⊢
  intro g hg
  have sum : ∀ u : ι → K, ∑ k, u k • Function.update v i (v i + c • v j) k = ∑ k,
      u k • v k + (u i * c) • v j := by
    intro u
    have : ∀ k, u k • Function.update v i (v i + c • v j) k = u k • v k + if k =
        i then (u i * c) • v j else 0 := by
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

theorem aux_eq_lem_3762 {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (hs : AuxNs163 top bot)
    (c : B → R) (w : σ → 𝒜 → R) (b : B) : auxDef_653 top bot c w (bot b) = w (bot b) := by
  funext l
  simp [auxDef_653, hs.2]

theorem mem_of_finset_lem_54 {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] [DecidableEq B]
    {top bot : B → σ} (hs : AuxNs163 top bot) (c : B → R) (w : σ → 𝒜 → R) {b : B} {s : Finset B}
    (hb : b ∉ s) :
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
  have h : aux_decl_973 S (fun x => a x - b x) (fun x => a x - b x) =
      aux_decl_973 S a a - aux_decl_973 S a b - aux_decl_973 S b a + aux_decl_973 S b b := by
    simp only [aux_decl_973, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [h, aux_eq_lem_8375 S b a]
  ring

end DistNnrealNs4

theorem _root_.aux_sym_5167.aux_sym_10058.AuxNs4887.aux_lem_19077 : auxDef_2014 := by
  intro A n S P 𝒜 σ _ _ _ _ w E hP hw hU
  have C := (S.cont P hP).aux_sym_5969
  have hip : ∀ a b, aux_sym_6129 (S.aux_sym_283 w a P E) (S.aux_sym_283 w b P E) = aux_decl_973 S (fun x => (a x : ℝ)) fun x =>
      (b x : ℝ) :=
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
        ∀ a : σ × Fin n → ℝ≥0, (∀ β, c β = 0 ∨ ∀ l, aux_sym_5807 (fun j => a (top β, j)) l ≤
            aux_sym_5807 (fun j => a (bot β, j)) l) →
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
        have mat : (Matrix.of fun α l =>
            P.2 (auxDef_653 top bot (fun β => if β ∈ insert b s then c β else 0) w α l)) =
            (Matrix.of fun α l => P.2 (w₀ α l)).updateRow (top b)
              ((Matrix.of fun α l => P.2 (w₀ α l)) (top b) +
                (((P.1 : ℕ) : AuxNs265 P.1) ^ 0 * P.2 (c b)) • (Matrix.of fun α l => P.2 (w₀ α l))
                    (bot b)) := by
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
    have e : auxDef_653 top bot (fun β => if β ∈ (Finset.univ : Finset B) then c β else 0) w =
        auxDef_653 top bot c w := by
      simp
    rw [← e]
    exact key Finset.univ
  · intro a x hx
    rw [← hn a]
    exact dist_le_of_nnreal_lem_63 (hnormal a) hx

end aux_sym_5167.aux_sym_10058.AuxNs4887.AuxNs2398

end

end
