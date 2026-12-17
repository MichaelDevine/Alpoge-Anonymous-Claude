import Proofs.Prime.PrimeExpLogEq2
import Proofs.Matrix.MatrixExpLog6

noncomputable section

namespace aux_sym_5167.AuxNs436.AuxNs5831

open aux_sym_4157 Matrix aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field aux_sym_5167.V.aux_sym_6479 aux_sym_5167.V.AuxNs1934 aux_sym_5167.AuxNs105.AuxNs2938
open aux_sym_5167.V.aux_sym_6479.aux_sym_66 (aux_sym_195)
open Fintype (card)

theorem aux_decl_21 {G G' : ℕ → ℕ} (hS : AuxNs226) (hP : aux_sym_6479.aux_sym_66.AuxNs1230) (hL : Lift G G') (h_step_40194 : AuxNs32.AuxNs263 G)
    (hV : AuxNs1781 G) (hC : intermediateFieldDerivationRingHomDef_4 G) (X : AuxStruct121) (A : AuxNs4166 X) (Φ : Finset X.K) (g : ℕ) (J : ℝ)
    (hR : X.AuxNs1374 g (G' g) J) (hΦ : X.AuxNs2493 g Φ) (k : Fin X.m) :
    ∃ t : ℚ, t ≠ 0 ∧ ∀ w, ∃ c : Fin X.s → ℚ, ∀ f ∈ Φ,
      aux_sym_5179 w (t * X.row A.aux_sym_1508 f (Fin.castAdd X.s k) + ∑ a, c a * X.row X.D f a) ≤ bound (J / (g + 1)) w := by
  classical
  have hG : aux_sym_8606 G := hL.1
  have aux_sym_2965 : AuxNs302 g X.toAuxStruct16 X.y X.c X.w := hR.1
  have hy : AlgebraicIndependent ℚ X.y := aux_sym_2965.indep
  have aux_sym_446 := aux_sym_2965.card_le
  simp only [Fintype.card_sum, Fintype.card_fin] at aux_sym_446
  have hms : X.m + X.s ≤ g := by omega
  have hγ : card X.γ ≤ g := by omega
  have h_step_32240 := h_step_40194.1
  have h_step_50180 := h_step_40194.2.1
  have h_step_10585 := h_step_40194.2.2.2.2.2.2.2.1
  have h_step_38058 : X.D = fun a => A.aux_sym_1508 (Fin.natAdd X.m a) := funext fun a => (A.vertical a).symm
  have hΦs : ∀ f ∈ Φ, aux_sym_9536 (g + 2) X.y f := fun f hf => AuxNs2937.aux_sym_10705 (hΦ.1.2 f hf) (by omega)
  have hcs : ∀ i, aux_sym_9536 (g + 2) X.y (X.c (X.j i)) := fun i =>
    AuxNs2937.aux_sym_10705 (aux_sym_340.AuxNs1808.aux_lem_13324 X.y (Sum.inl i)) (by omega)
  have hfr : ∀ f ∈ Φ, ∀ I : Fin X.s → Φ, ∀ i, aux_sym_9536 (g + 2) X.y (aux_sym_288 X k f (Subtype.val ∘ I) i) := by
    intro f hf I i
    refine Fin.addCases (motive := fun i => aux_sym_9536 (g + 2) X.y (aux_sym_288 X k f (Subtype.val ∘ I) i))
      (fun i => ?_) (fun b => ?_) i
    · by_cases h : i = k
      · rw [h, aux_eq_lem_3937]
        exact hΦs f hf
      · rw [aux_eq_lem_11957 h]
        exact hcs i
    · rw [aux_eq_lem_2957]
      exact hΦs _ (I b).2
  obtain ⟨g₁, hg₁⟩ : ∃ n, n = G (G (G (g + 2))) + (X.m + X.s) + card ((Fin X.s → Φ) × Φ) := ⟨_, rfl⟩
  have h_step_32987 : card ((Fin X.s → Φ) × Φ) = Φ.card ^ X.s * Φ.card := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have aux_sym_10106 : g₁ ≤ G^[6] g := by
    rw [hg₁, h_step_32987]
    exact aux_le_lem_9092 hG hΦ.1.1 (by omega) hms
  have h3g : g + 2 ≤ G (G (G (g + 2))) := hG.aux_sym_582 3 (g + 2)
  have h7 : G g₁ ≤ G^[7] g := hG.aux_le_lem_6 aux_sym_10106
  have h_step_21241 : G (G g₁) ≤ G^[8] g := hG.aux_le_lem_6 h7
  have h_step_31993 : g₁ < G g₁ := hG.aux_sym_117 g₁
  have h_step_35702 : G g₁ < G (G g₁) := hG.aux_sym_117 (G g₁)
  have h_step_46763 : X.AuxNs1374 (G g₁) (G (G g₁)) J :=
    AuxNs2937.AuxStruct121.aux_lem_20275 X hR (by omega) (hL.le h_step_21241 (by norm_num))
  have h_step_33602 := (hV X (G g₁) J).2 h_step_46763
  have hmem : ∀ x, aux_sym_9536 (G g₁) X.y x → x ∈ X.z.A := fun x hx =>
    h_step_46763.2.2.2 x (AuxNs2937.aux_sym_10705 hx h_step_35702.le)
  have aux_sym_10764 : ∀ x, aux_sym_9536 (G (G (G (g + 2)))) X.y x → aux_sym_9536 (G g₁) X.y x := fun x hx =>
    AuxNs2937.aux_sym_10705 hx (by omega)
  have h_step_31538 : G (G (g + 2)) ≤ G (G (G (g + 2))) := (hG.aux_sym_117 _).le
  have h_step_1308 : ∀ r {x : X.K}, aux_sym_9536 (g + 2) X.y x → A.aux_sym_1508 r x / x ∈ X.z.A := fun r x hx =>
    hmem _ (aux_sym_10764 _ (AuxNs2937.aux_sym_10705 (aux_lem_31780 A h_step_32240 h_step_10585 hy hms r hx) h_step_31538))
  have h_step_20056 : ∀ a {x : X.K}, aux_sym_9536 (g + 2) X.y x → X.D a x / x ∈ X.z.A := fun a x hx => by
    rw [← A.vertical a]
    exact h_step_1308 _ hx
  let B := {p : (Fin X.s → Φ) × Φ // aux_sym_7846 (⇑A.aux_sym_1508) (aux_sym_288 X k p.2 (Subtype.val ∘ p.1)) ≠ 0}
  let u : B → Fin (X.m + X.s) → X.K := fun p => aux_sym_288 X k p.1.2 (Subtype.val ∘ p.1.1)
  have hB : card B ≤ card ((Fin X.s → Φ) × Φ) := Fintype.card_subtype_le _
  have hlj : ∀ p : B, aux_sym_9536 g₁ X.y (aux_sym_7846 (⇑A.aux_sym_1508) (u p)) := fun p =>
    AuxNs2937.aux_sym_10705 (aux_lem_23656 A hG h_step_32240 h_step_10585 h_step_50180 hy hms (fun r => r) (u p)
      (by simp only [Fintype.card_fin]; exact hms) (hfr _ p.1.2.2 p.1.1)) (by omega)
  obtain ⟨ψ, S, 𝒢, h_step_44751, h_step_8165, h_step_32760, hz⟩ := hC g₁ X.toAuxStruct16 (Fin X.m ⊕ Fin X.s) X.γ X.ι X.y X.c X.w
    (AuxNs2937.AuxStruct121.aux_sym_7553 X hR.1 (by omega)) X.K A.intermediate_field_fld_2 (RingHom.id X.K) (X.m + X.s) A.aux_sym_1508 X.T rfl B u
    (by omega) (fun p i => AuxNs2937.aux_sym_10705 (hfr _ p.1.2.2 p.1.1 i) (by omega)) fun p => ⟨p.2, hlj p⟩
  obtain ⟨hψ, aux_sym_7917⟩ := hz ℚ X.z fun f hf => hmem f (h_step_44751.2 f hf)
  have aux_sym_1515 : ∀ x, aux_sym_9536 (G g₁) X.y x → x ≠ 0 → X.z.val x ≠ 0 := fun x hx h0 => (h_step_33602 x hx).1 h0
  have aux_sym_514 : ∀ i, aux_sym_9536 (G g₁) X.y (X.c (X.j i)) := fun i => aux_sym_10764 _ (AuxNs2937.aux_sym_10705 (hcs i) h3g)
  have h_step_8070 : ∀ i, X.z.val (X.c (X.j i)) ≠ 0 := fun i => aux_sym_1515 _ (aux_sym_514 i) (hy.ne_zero (Sum.inl i))
  have hci : ∀ i, X.z.val (X.c (X.j i))⁻¹ ≠ 0 := fun i => by
    rw [(AuxNs2937.aux_sym_63 X.z X.isLocal (hmem _ (aux_sym_514 i)) (h_step_8070 i)).2]
    exact inv_ne_zero (h_step_8070 i)
  obtain ⟨aux_sym_6279, h_step_28935⟩ : ∃ x : ℚ, x = ∏ i ∈ Finset.univ.erase k, X.z.val (X.c (X.j i))⁻¹ := ⟨_, rfl⟩
  obtain ⟨aux_sym_10647, h_step_30864⟩ : ∃ x : ℚ, x = ∏ a ∈ S, ((X.z.val a).den : ℚ) := ⟨_, rfl⟩
  have h_step_53400 : aux_sym_6279 ≠ 0 := by
    rw [h_step_28935]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hci i
  have h_step_44999 : aux_sym_10647 ≠ 0 := by
    rw [h_step_30864]
    exact Finset.prod_ne_zero_iff.2 fun a _ => by exact_mod_cast (X.z.val a).den_nz
  obtain ⟨t, h_step_40009⟩ : ∃ x : ℚ, x = X.z.val ψ * aux_sym_6279 * aux_sym_10647 := ⟨_, rfl⟩
  have h_step_41258 : 1 ≤ G' g := hL.le (i := 1) (show 1 ≤ G^[1] g from Nat.one_le_of_lt (hG.aux_sym_117 g)) (by norm_num)
  have hP0 : (0 : ℝ) < G' g := by exact_mod_cast h_step_41258
  have hPJ : (G' g : ℝ) ≤ J := hR.2.2.1.1
  have h_step_49997 : 0 ≤ J / G' g := div_nonneg (hP0.le.trans hPJ) hP0.le
  have h_step_15598 : ∀ c : X.γ, ht (X.z.val (X.c c)) ≤ J / G' g := fun c => by
    rw [le_div_iff₀ hP0, mul_comm]
    exact hR.2.2.1.2 c
  have h_step_38792 : ∑ c, ht (X.z.val (X.c c)) ≤ g * (J / G' g) := by
    calc ∑ c, ht (X.z.val (X.c c)) ≤ ∑ _c : X.γ, J / G' g := Finset.sum_le_sum fun c _ => h_step_15598 c
      _ = card X.γ * (J / G' g) := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ g * (J / G' g) := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ) h_step_49997
  have h_step_15706 : S.card ≤ G g₁ := (Finset.card_le_card h_step_32760).trans h_step_44751.1
  have hσ : ∑ a ∈ S, ht (X.z.val a) ≤ G g₁ * (G (G g₁) * (1 + g * (J / G' g))) := by
    have hS1 : ∀ a ∈ S, ht (X.z.val a) ≤ G (G g₁) * (1 + g * (J / G' g)) := fun a haS =>
      ((h_step_33602 a (h_step_44751.2 a (h_step_32760 haS))).2.2 (h_step_8165 a haS)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
    calc ∑ a ∈ S, ht (X.z.val a) ≤ ∑ _a ∈ S, G (G g₁) * (1 + g * (J / G' g)) := Finset.sum_le_sum hS1
      _ = S.card * (G (G g₁) * (1 + g * (J / G' g))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ G g₁ * (G (G g₁) * (1 + g * (J / G' g))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_15706)
          (mul_nonneg (Nat.cast_nonneg _) (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) h_step_49997)))
  have h_step_20240 : g + 1 ≤ G^[8] g := (by omega : g + 1 ≤ g + 8).trans (hG.aux_le_lem_9459 8 g)
  have h_step_22423 : (g + 1) * (G g₁ + G g₁ * G (G g₁) * (g + 1)) ≤ G' g := by
    have h_step_33036 := hG.up h7 (show 7 ≤ 8 by norm_num)
    have aux_sym_1340 := hG.aux_sym_351 h_step_33036 h_step_21241
    have aux_sym_10327 := hG.aux_sym_351 aux_sym_1340 (hG.up h_step_20240 (show 8 ≤ 8 + 1 by norm_num))
    have h_step_19138 := hG.aux_sym_266 (hG.up h_step_33036 (show 8 ≤ 8 + 1 + 1 by norm_num)) aux_sym_10327
    have h_step_46467 := hG.aux_sym_351 (hG.up h_step_20240 (show 8 ≤ 8 + 1 + 1 + 1 by norm_num)) h_step_19138
    exact hL.le h_step_46467 (by norm_num)
  have hQ : ((g : ℝ) + 1) * (G g₁ + G g₁ * G (G g₁) * (g + 1)) ≤ G' g := by exact_mod_cast h_step_22423
  have hinfty : (G g₁ : ℝ) * Real.exp (∑ a ∈ S, ht (X.z.val a)) ≤ Real.exp (J / (g + 1)) :=
    aux_le_lem_1514 (G g₁) (G (G g₁)) g (G' g) J _ (by omega) hP0 hPJ hσ hQ
  refine ⟨t, by rw [h_step_40009]; exact mul_ne_zero (mul_ne_zero hψ h_step_53400) h_step_44999, fun w => ?_⟩
  haveI : Nonempty (Fin X.s → Φ) := ⟨fun b => ⟨X.T b, (hΦ.2.2 b).1⟩⟩
  obtain ⟨aux_sym_1926, hIm⟩ := Finite.exists_max fun I : Fin X.s → Φ => aux_sym_5179 w (X.z.val (aux_sym_7846 X.D (Subtype.val ∘ I)))
  obtain ⟨I, hI⟩ : ∃ I : Fin X.s → X.K, I = Subtype.val ∘ aux_sym_1926 := ⟨_, rfl⟩
  have hIs : ∀ b, aux_sym_9536 (g + 2) X.y (I b) := fun b => by
    rw [hI]
    exact hΦs _ (aux_sym_1926 b).2
  have h_step_19878 : X.z.val (aux_sym_7846 X.D I) = (matrixDef_283 X I).det := det_eq_lem_44 fun a b => h_step_20056 a (hIs b)
  have aux_sym_4786 : X.z.val (aux_sym_7846 X.D X.T) ≠ 0 := by
    refine aux_sym_1515 _ ?_ (aux_ne_zero_lem_307 fun b => hΦ.2.1 _ (hΦ.2.2 b).1)
    rw [h_step_38058]
    exact aux_sym_10764 _ (aux_lem_23656 A hG h_step_32240 h_step_10585 h_step_50180 hy hms (Fin.natAdd X.m) X.T
      (by simp only [Fintype.card_fin]; omega) fun b => hΦs _ (hΦ.2.2 b).1)
  have h_step_35628 : X.z.val (aux_sym_7846 X.D I) ≠ 0 := by
    intro h0
    have h1 : aux_sym_5179 w (X.z.val (aux_sym_7846 X.D X.T)) ≤ aux_sym_5179 w (X.z.val (aux_sym_7846 X.D I)) := by
      rw [hI]
      exact hIm fun b => ⟨X.T b, (hΦ.2.2 b).1⟩
    have h2 : 0 < aux_sym_5179 w (X.z.val (aux_sym_7846 X.D X.T)) := by
      rw [← hP.1]
      exact (aux_sym_195 w).pos aux_sym_4786
    have h3 : aux_sym_5179 w (0 : ℚ) = 0 := by
      rw [← hP.1]
      exact map_zero _
    rw [h0, h3] at h1
    linarith
  have aux_sym_6395 : IsUnit (matrixDef_283 X I).det := isUnit_iff_ne_zero.2 (by rw [← h_step_19878]; exact h_step_35628)
  obtain ⟨rk, hrk⟩ : ∃ v : Fin X.s → ℚ, v = fun b => X.row A.aux_sym_1508 (I b) (Fin.castAdd X.s k) := ⟨_, rfl⟩
  obtain ⟨c₀, h_step_39304⟩ : ∃ v : Fin X.s → ℚ, v = -(rk ᵥ* (matrixDef_283 X I)⁻¹) := ⟨_, rfl⟩
  have aux_sym_6589 : c₀ ᵥ* matrixDef_283 X I = -rk := by
    rw [h_step_39304, Matrix.neg_vecMul, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ aux_sym_6395, Matrix.vecMul_one]
  have hc₀ : ∀ b, X.row A.aux_sym_1508 (I b) (Fin.castAdd X.s k) + ∑ a, c₀ a * X.row X.D (I b) a = 0 := by
    intro b
    have h := congrFun aux_sym_6589 b
    simp only [Matrix.vecMul, dotProduct, Pi.neg_apply, matrixDef_283, Matrix.of_apply, hrk] at h
    linarith
  refine ⟨fun a => t * c₀ a, fun f hf => ?_⟩
  obtain ⟨aux_sym_4796, h_step_26486⟩ : ∃ x : ℚ, x = X.row A.aux_sym_1508 f (Fin.castAdd X.s k) + ∑ a, c₀ a * X.row X.D f a :=
    ⟨_, rfl⟩
  have aux_sym_4200 : t * X.row A.aux_sym_1508 f (Fin.castAdd X.s k) + ∑ a, t * c₀ a * X.row X.D f a = t * aux_sym_4796 := by
    rw [h_step_26486, mul_add, Finset.mul_sum]
    simp only [mul_assoc]
  beta_reduce
  rw [aux_sym_4200, ← hP.1]
  have h_step_5025 : ∀ i, aux_sym_9536 (g + 2) X.y (aux_sym_288 X k f I i) := by
    rw [hI]
    exact hfr f hf aux_sym_1926
  have h_step_55136 : X.z.val (aux_sym_7846 (⇑A.aux_sym_1508) (aux_sym_288 X k f I)) = aux_sym_6279 * X.z.val (aux_sym_7846 X.D I) * aux_sym_4796 := by
    rw [det_eq_lem_8 A fun r i => h_step_1308 r (h_step_5025 i), det_finset_eq_lem A hS k f I c₀ hc₀, h_step_19878, ← h_step_26486, ← h_step_28935]
  have hpos : 0 < aux_sym_195 w (X.z.val (aux_sym_7846 X.D I)) := (aux_sym_195 w).pos h_step_35628
  by_cases hB0 : aux_sym_7846 (⇑A.aux_sym_1508) (aux_sym_288 X k f I) = 0
  · have h0 : aux_sym_4796 = 0 := by
      rw [hB0, AuxNs2937.aux_sym_290] at h_step_55136
      rcases mul_eq_zero.1 h_step_55136.symm with h | h
      · exact absurd h (mul_ne_zero h_step_53400 h_step_35628)
      · exact h
    rw [h0, mul_zero, map_zero]
    exact aux_le_lem_2798 _ w
  have hBI : aux_sym_7846 (⇑A.aux_sym_1508) (aux_sym_288 X k f (Subtype.val ∘ aux_sym_1926)) ≠ 0 := by
    rw [← hI]
    exact hB0
  let p : B := ⟨(aux_sym_1926, ⟨f, hf⟩), hBI⟩
  obtain ⟨aux_sym_4542, hmw⟩ : ∃ x : ℝ, x = ∏ a ∈ S, max 1 (aux_sym_5179 w (X.z.val a)) := ⟨_, rfl⟩
  have aux_sym_3753 : ∀ T : Finset X.K, 1 ≤ ∏ a ∈ T, max 1 (aux_sym_5179 w (X.z.val a)) := fun T =>
    Finset.prod_induction _ (fun x => 1 ≤ x) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
      fun x _ => le_max_left _ _
  have hm1 : 1 ≤ aux_sym_4542 := by
    rw [hmw]
    exact aux_sym_3753 S
  have ha : ∀ a ∈ S, aux_sym_195 w (X.z.val a) ≤ aux_sym_4542 := by
    intro a haS
    rw [hP.1, hmw, ← Finset.mul_prod_erase S (fun x => max 1 (aux_sym_5179 w (X.z.val x))) haS]
    exact (le_max_right _ _).trans (le_mul_of_one_le_right (zero_le_one.trans (le_max_left _ _)) (aux_sym_3753 _))
  obtain ⟨e, he0, hinf, hnon⟩ := aux_sym_7917 (aux_sym_195 w) aux_sym_4542 hm1 ha p
  have h_step_30069 : X.z.val (aux_sym_7846 X.D (aux_sym_288 X k f (Subtype.val ∘ aux_sym_1926) ∘ e)) ≠ 0 := he0
  have h_step_50490 : aux_sym_195 w (X.z.val ψ * X.z.val (aux_sym_7846 (⇑A.aux_sym_1508) (aux_sym_288 X k f (Subtype.val ∘ aux_sym_1926)))) ≤
      G g₁ * aux_sym_4542 * aux_sym_195 w (X.z.val (aux_sym_7846 X.D (aux_sym_288 X k f (Subtype.val ∘ aux_sym_1926) ∘ e))) := hinf
  have h_step_46951 : IsNonarchimedean (aux_sym_195 w) →
      aux_sym_195 w (X.z.val ψ * X.z.val (aux_sym_7846 (⇑A.aux_sym_1508) (aux_sym_288 X k f (Subtype.val ∘ aux_sym_1926)))) ≤
        aux_sym_4542 * aux_sym_195 w (X.z.val (aux_sym_7846 X.D (aux_sym_288 X k f (Subtype.val ∘ aux_sym_1926) ∘ e))) := hnon
  rw [← hI] at h_step_30069 h_step_50490 h_step_46951
  have hcol : ∀ b, ∃ q : Φ, aux_sym_288 X k f I (e b) = q := by
    intro b
    refine Fin.addCases (motive := fun i => e b = i → ∃ q : Φ, aux_sym_288 X k f I i = q)
      (fun i hi => ?_) (fun b' _ => ⟨aux_sym_1926 b', by rw [aux_eq_lem_2957, hI]; rfl⟩) (e b) rfl
    by_cases hik : i = k
    · rw [hik]
      exact ⟨⟨f, hf⟩, aux_eq_lem_3937 k f I⟩
    · refine (h_step_30069 ?_).elim
      rw [aux_eq_zero_lem_348 A (aux_sym_288 X k f I ∘ e) b i (by rw [Function.comp_apply, hi, aux_eq_lem_11957 hik]),
        AuxNs2937.aux_sym_290]
  choose I' hI' using hcol
  have hcomp : aux_sym_288 X k f I ∘ e = Subtype.val ∘ I' := funext fun b => hI' b
  have hJ' : aux_sym_195 w (X.z.val (aux_sym_7846 X.D (aux_sym_288 X k f I ∘ e))) ≤ aux_sym_195 w (X.z.val (aux_sym_7846 X.D I)) := by
    rw [hcomp, hP.1, hP.1, hI]
    exact hIm I'
  have aux_sym_8526 : t * aux_sym_4796 * X.z.val (aux_sym_7846 X.D I) =
      aux_sym_10647 * (X.z.val ψ * X.z.val (aux_sym_7846 (⇑A.aux_sym_1508) (aux_sym_288 X k f I))) := by
    rw [h_step_55136, h_step_40009]
    ring
  have hA : aux_sym_195 w (t * aux_sym_4796) * aux_sym_195 w (X.z.val (aux_sym_7846 X.D I)) =
      aux_sym_195 w aux_sym_10647 * aux_sym_195 w (X.z.val ψ * X.z.val (aux_sym_7846 (⇑A.aux_sym_1508) (aux_sym_288 X k f I))) := by
    rw [← map_mul, ← map_mul, aux_sym_8526]
  have aux_sym_8200 : aux_sym_195 w aux_sym_10647 * aux_sym_4542 ≤ ∏ a ∈ S, bound (ht (X.z.val a)) w := by
    rw [h_step_30864, hmw, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun a _ => mul_nonneg ((aux_sym_195 w).nonneg _) (zero_le_one.trans (le_max_left _ _)))
      fun a _ => ?_
    rw [hP.1]
    exact le_of_option_lem_10 w (X.z.val a)
  have hm0 : 0 ≤ aux_sym_4542 := zero_le_one.trans hm1
  rcases w with _ | q
  · have h1 : aux_sym_195 none (t * aux_sym_4796) * aux_sym_195 none (X.z.val (aux_sym_7846 X.D I)) ≤
        G g₁ * (aux_sym_195 none aux_sym_10647 * aux_sym_4542) * aux_sym_195 none (X.z.val (aux_sym_7846 X.D I)) := by
      rw [hA]
      calc aux_sym_195 none aux_sym_10647 * aux_sym_195 none (X.z.val ψ * X.z.val (aux_sym_7846 (⇑A.aux_sym_1508) (aux_sym_288 X k f I)))
          ≤ aux_sym_195 none aux_sym_10647 * (G g₁ * aux_sym_4542 * aux_sym_195 none (X.z.val (aux_sym_7846 X.D I))) :=
            mul_le_mul_of_nonneg_left (h_step_50490.trans (mul_le_mul_of_nonneg_left hJ'
              (mul_nonneg (Nat.cast_nonneg _) hm0))) ((aux_sym_195 none).nonneg _)
        _ = G g₁ * (aux_sym_195 none aux_sym_10647 * aux_sym_4542) * aux_sym_195 none (X.z.val (aux_sym_7846 X.D I)) := by ring
    calc aux_sym_195 none (t * aux_sym_4796) ≤ G g₁ * (aux_sym_195 none aux_sym_10647 * aux_sym_4542) := le_of_mul_le_mul_right h1 hpos
      _ ≤ G g₁ * ∏ a ∈ S, bound (ht (X.z.val a)) none := mul_le_mul_of_nonneg_left aux_sym_8200 (Nat.cast_nonneg _)
      _ = G g₁ * Real.exp (∑ a ∈ S, ht (X.z.val a)) := by rw [prod_lem_77]; rfl
      _ ≤ bound (J / (g + 1)) none := hinfty
  · have h1 : aux_sym_195 (some q) (t * aux_sym_4796) * aux_sym_195 (some q) (X.z.val (aux_sym_7846 X.D I)) ≤
        aux_sym_195 (some q) aux_sym_10647 * aux_sym_4542 * aux_sym_195 (some q) (X.z.val (aux_sym_7846 X.D I)) := by
      rw [hA]
      calc aux_sym_195 (some q) aux_sym_10647 * aux_sym_195 (some q) (X.z.val ψ * X.z.val (aux_sym_7846 (⇑A.aux_sym_1508) (aux_sym_288 X k f I)))
          ≤ aux_sym_195 (some q) aux_sym_10647 * (aux_sym_4542 * aux_sym_195 (some q) (X.z.val (aux_sym_7846 X.D I))) :=
            mul_le_mul_of_nonneg_left ((h_step_46951 (hP.2.1 q)).trans (mul_le_mul_of_nonneg_left hJ' hm0))
              ((aux_sym_195 (some q)).nonneg _)
        _ = aux_sym_195 (some q) aux_sym_10647 * aux_sym_4542 * aux_sym_195 (some q) (X.z.val (aux_sym_7846 X.D I)) := by ring
    calc aux_sym_195 (some q) (t * aux_sym_4796) ≤ aux_sym_195 (some q) aux_sym_10647 * aux_sym_4542 := le_of_mul_le_mul_right h1 hpos
      _ ≤ ∏ a ∈ S, bound (ht (X.z.val a)) (some q) := aux_sym_8200
      _ = bound (J / (g + 1)) (some q) := by rw [prod_lem_77]; rfl

end aux_sym_5167.AuxNs436.AuxNs5831
