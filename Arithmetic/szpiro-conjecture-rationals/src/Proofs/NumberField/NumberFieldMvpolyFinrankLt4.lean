module
public import Proofs.NumberField.NumberFieldPlaceMvpoly14

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.aux_sym_8946
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V.aux_sym_7037.Field aux_sym_5167.V.AuxNs6103
open Fintype (card)

variable {G G' : ℕ → ℕ}

private theorem aux_sym_3933 (hG : aux_sym_8606 G) (b : ℕ) : b < G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

private theorem aux_le_lem_5421 (hG : aux_sym_8606 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  calc G^[i] b ≤ G^[i] b' := hG.1.iterate i hb
    _ ≤ G^[k] (G^[i] b') :=
      Function.id_le_iterate_of_id_le (f := G) (fun x => (aux_sym_3933 hG x).le) k (G^[i] b')
    _ = G^[i + k] b' := by rw [add_comm i k, Function.iterate_add_apply]

private theorem aux_le_lem_6918 (hG : aux_sym_8606 G) {i b x y : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have h2 : (G^[i] b + 2) ^ 2 ≤ (G^[i] b + 2) ^ (G^[i] b + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h_step_16401 := hG.2 (G^[i] b)
  have hxy : x * y ≤ G^[i] b * G^[i] b := Nat.mul_le_mul hx hy
  constructor <;> nlinarith

private theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem aux_lem_7501 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : aux_sym_6190 e t) : aux_sym_6190 e' t :=
  let ⟨H, hH, hb, hz⟩ := ht
  ⟨H, hH, aux_sym_6714 h hb, hz⟩

private theorem aux_sym_3880 {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K}
    (h : g ≤ g') (hx : AuxNs6360 g w x) : AuxNs6360 g' w x :=
  let ⟨a, b, ha, hb, aux_sym_989, hab⟩ := hx
  ⟨a, b, aux_sym_6714 h ha, aux_sym_6714 h hb, aux_sym_989, hab⟩

private theorem aux_sym_9639 {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {g g' : ℕ} (h : g ≤ g')
    (hP : auxDef_4018 g P T) : auxDef_4018 g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => aux_lem_7501 h (hP.2.2.1 b),
    fun j => aux_sym_6714 h (hP.2.2.2 j)⟩

private theorem aux_lem_530 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {a b : K} (ha : a ∈ z.A)
    (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  simp only [AuxStruct13.val, ha, hb, add_mem ha hb, ↓reduceDIte]
  exact map_add z.φ ⟨a, ha⟩ ⟨b, hb⟩

private theorem aux_lem_585 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {a b : K} (ha : a ∈ z.A)
    (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  simp only [AuxStruct13.val, ha, hb, mul_mem ha hb, ↓reduceDIte]
  exact map_mul z.φ ⟨a, ha⟩ ⟨b, hb⟩

private theorem aux_sym_10227 {K F ι : Type} [Field K] [Field F] (z : AuxStruct13 K F) (x : ι → K)
    (hx : ∀ l, x l ∈ z.A) (p : MvPolynomial ι ℤ) :
    aeval x p ∈ z.A ∧ z.val (aeval x p) = aeval (fun l => z.val (x l)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have ha : (a : K) ∈ z.A := intCast_mem z.A a
    rw [show aeval x (C a) = (a : K) by simp,
      show aeval (fun l => z.val (x l)) (C a) = (a : F) by simp]
    refine ⟨ha, ?_⟩
    simp only [AuxStruct13.val, ha, ↓reduceDIte]
    rw [show (⟨(a : K), ha⟩ : z.A) = (a : z.A) by ext; simp, map_intCast]
  | add p p' hp hp' =>
    rw [map_add, map_add, aux_lem_530 z hp.1 hp'.1, hp.2, hp'.2]
    exact ⟨add_mem hp.1 hp'.1, rfl⟩
  | mul_X p l hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X, aux_lem_585 z hp.1 (hx l), hp.2]
    exact ⟨mul_mem hp.1 (hx l), rfl⟩

private theorem aux_le_lem_15 (hGG' : Lift G G') {g d m R : ℕ} (hm : m ≤ g) (hR : R ≤ G g) :
    m * G (G g + d) + (m + 2) * R ≤ G' (g + d) := by
  have hG := hGG'.1
  have h1 : G g ≤ G^[1] (g + d) := aux_le_lem_5421 hG (i := 1) (j := 1) le_rfl (by omega)
  have h0 : g + d ≤ G^[1] (g + d) := aux_le_lem_5421 hG (i := 0) (by omega) le_rfl
  have h3 := (aux_le_lem_6918 hG h1 (show d ≤ G^[1] (g + d) by omega)).1
  have h4 : G (G g + d) ≤ G^[3] (g + d) := by
    rw [Function.iterate_succ_apply']; exact hG.1 h3
  have h5 : m ≤ G^[3] (g + d) :=
    (show m ≤ G^[0] (g + d) by simp; omega).trans (aux_le_lem_5421 hG (by omega) le_rfl)
  have aux_sym_10106 := (aux_le_lem_6918 hG h5 h4).2
  have h7 : m + 2 ≤ G^[1] (g + d) := by
    have := hG.2 (g + d)
    have : g + d + 2 ≤ (g + d + 2) ^ (g + d + 2) := Nat.le_self_pow (by omega) _
    simp only [Function.iterate_one]; omega
  have h_step_21241 := (aux_le_lem_6918 hG h7 (hR.trans h1)).2
  have h_step_256 := (aux_le_lem_6918 hG aux_sym_10106
    (h_step_21241.trans (aux_le_lem_5421 hG (show 1 + 1 ≤ 4 by omega) le_rfl))).1
  exact h_step_256.trans ((aux_le_lem_5421 hG (show 4 + 1 ≤ 99 by omega) le_rfl).trans (hGG'.2 _))

private theorem aux_le_lem_1332 (hG : aux_sym_8606 G) {g m : ℕ} (hm : m ≤ g) :
    (m : ℝ) * (1 / (G g + 1)) ≤ 1 / (g + 1) := by
  have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h : m * (g + 1) ≤ G g + 1 := by nlinarith [hG.2 g]
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast h

theorem aux_lem_12116 : AuxNs900 := by
  intro hsum h_step_40890 G G' hGG' h_step_53332 h_step_16316 hcover hframe g P T m k N f 𝒞 p q h_step_35907 h_step_55255 h𝒞 hp
    hpq F _ _ y hy
  classical
  have hG := hGG'.1
  obtain ⟨h_step_22263, h_step_27887, -, -, -, -, -, -, h_step_51424, -⟩ := h_step_53332
  have hm : m ≤ g := by have := h𝒞.1; omega
  have hlift : ∀ i, i ≤ 99 → ∀ e, e ≤ G^[i] g → e ≤ G' g := fun i hi e he =>
    he.trans ((aux_le_lem_5421 hG hi le_rfl).trans (hGG'.2 g))
  obtain ⟨aux_sym_6778, h_step_35349, hfin⟩ := h_step_40890 P F y
  have hD : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hL : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg this]
  have hh := logHeight_nonneg y
  have aux_sym_6647 : (fun i => aeval y (p i)) = 0 → logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤
      m * P.logSumDef_13 y + (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
        G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := fun h0 => by
    rw [h0, logHeight_zero, zero_div]
    have := mul_nonneg (Nat.cast_nonneg m) h_step_35349
    have : (0 : ℝ) ≤ (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) := by positivity
    have : (0 : ℝ) ≤ G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by positivity
    linarith
  by_cases h0 : ∀ i, aeval P.x (p i) = 0
  · exact .inr (aux_sym_6647 (funext fun i => hy _ (h0 i)))
  push Not at h0
  obtain ⟨i₀, hi₀⟩ := h0
  have hf₀ : f i₀ ≠ 0 := fun h => hi₀ (by rw [← hpq, h, mul_zero])
  obtain ⟨n, R, u, h_step_4515, hnR, h_step_953, h_step_55065, hR, hu, aux_sym_5952, hb⟩ :=
    hcover g P T m k N f 𝒞 (fun h => hf₀ (congrFun h i₀)) h_step_55255 h_step_35907 h𝒞
  have h_step_47354 : g ≤ G g := (aux_sym_3933 hG g).le
  obtain ⟨h_step_4231, h_step_6598, hfr⟩ := hframe (G g) P T (Fin n) u (aux_sym_9639 h_step_47354 h_step_55255) h_step_35907
    (by simp only [Fintype.card_fin]; omega) (fun β i => aux_sym_3880 h_step_47354 (hu β i)) aux_sym_5952
  let E : AuxNs1828 := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := h_step_55255.2.1 }
  have h_step_14262 : ∀ l, aux_sym_9536 g E.y (P.x l) := h_step_55255.2.2.1
  have hpx : aux_sym_9536 (G g) E.y (aeval P.x (p i₀)) :=
    (h_step_27887 E g (Fin (P.M + 1))).1 P.x _ h_step_14262
      ⟨p i₀, 1, hp i₀, by simp [aux_sym_388, Nat.one_le_two_pow], by simp, by simp⟩
  have h_step_27853 : aux_sym_9536 (G^[2] g) E.y (f i₀)⁻¹ :=
    (h_step_22263 E (G g) _ _ (h_step_953.2 _ (h_step_55065 i₀)) (h_step_953.2 _ (h_step_55065 i₀))).2.2.2.1
  have hqs : aux_sym_9536 (G^[3] g) E.y q := by
    rw [(eq_div_iff hf₀).2 (hpq i₀), div_eq_mul_inv]
    exact (h_step_22263 E (G^[2] g) _ _
      (aux_lem_7501 (aux_le_lem_5421 hG (i := 1) (by omega) le_rfl) hpx) h_step_27853).2.1
  set 𝒢 := insert q (h_step_4515 ∪ h_step_4231) with h𝒢
  have h_step_34634 : AuxNs1384 (G^[5] g) E.y 𝒢 := by
    refine ⟨?_, ?_⟩
    · have a1 : h_step_4515.card ≤ G^[2] g :=
        h_step_953.1.trans (aux_le_lem_5421 hG (i := 1) (by omega) le_rfl)
      have a2 : h_step_4231.card ≤ G^[2] g := h_step_6598.1
      have a3 : 1 ≤ G^[3] g := (Nat.zero_le g).trans_lt (aux_sym_3933 hG g) |>.trans_le
        (aux_le_lem_5421 hG (i := 1) (by omega) le_rfl)
      have aux_sym_6438 : _ ≤ G^[3] g := (aux_le_lem_6918 hG a1 a2).1
      have aux_sym_6135 : _ ≤ G^[4] g := (aux_le_lem_6918 hG aux_sym_6438 a3).1
      calc 𝒢.card ≤ (h_step_4515 ∪ h_step_4231).card + 1 := Finset.card_insert_le _ _
        _ ≤ h_step_4515.card + h_step_4231.card + 1 := by gcongr; exact Finset.card_union_le _ _
        _ ≤ G^[4] g := aux_sym_6135
        _ ≤ G^[5] g := aux_le_lem_5421 hG (by omega) le_rfl
    · intro x hx
      simp only [h𝒢, Finset.mem_insert, Finset.mem_union] at hx
      rcases hx with rfl | hx | hx
      · exact aux_lem_7501 (aux_le_lem_5421 hG (by omega) le_rfl) hqs
      · exact aux_lem_7501 (aux_le_lem_5421 hG (i := 1) (by omega) le_rfl) (h_step_953.2 x hx)
      · exact aux_lem_7501 (aux_le_lem_5421 hG (i := 2) (by omega) le_rfl) (h_step_6598.2 x hx)
  have aux_sym_10797 : E.AuxStruct302 (G^[5] g) P.x := by
    have hT : P.n ≤ P.M + 1 := by
      simpa using Fintype.card_le_of_injective T (Function.Injective.of_comp h_step_55255.2.1.injective)
    have : P.M + 1 ≤ G^[5] g :=
      (show P.M + 1 ≤ G^[1] g by have := aux_sym_3933 hG g; have := h_step_55255.1; simp; omega).trans
        (aux_le_lem_5421 hG (by omega) le_rfl)
    refine ⟨by simp only [E, Fintype.card_fin]; omega, by simp only [Fintype.card_fin]; omega,
      fun l => aux_lem_7501 ((aux_sym_3933 hG g).le.trans ?_) (h_step_14262 l)⟩
    exact aux_le_lem_5421 hG (i := 1) (by omega) le_rfl
  obtain ⟨h, h_step_28942, hxh, aux_sym_2202⟩ := h_step_16316 E (G^[5] g) (Fin (P.M + 1)) P.x 𝒢 aux_sym_10797 P.intermediate_field_fld_3 h_step_34634
  by_cases hyh : aeval y h = 0
  ·
    obtain ⟨H, hH, h_step_53716, h_step_26561⟩ := h_step_51424 E (G (G^[5] g)) (Fin (P.M + 1)) P.x T h rfl
      (fun l => aux_lem_7501 (h_step_47354.trans (aux_le_lem_5421 hG (i := 1) (by omega) le_rfl
        |>.trans (le_of_lt (aux_sym_3933 hG _)))) (h_step_14262 l)) h_step_28942 hxh
    refine .inl ⟨H, hH, aux_sym_6714 (hlift 7 (by omega) _ ?_) h_step_53716, h_step_26561 F y hy hyh⟩
    simp only [← Function.iterate_succ_apply' G]; exact le_rfl
  obtain ⟨z, h_step_50332, hzx⟩ := aux_sym_2202 F y hy hyh
  have hzy : (fun b => z.val (P.x b)) = y := funext fun b => (hzx b).2
  have hz₁ : ∀ x ∈ h_step_4515, x ∈ z.A := fun x hx => h_step_50332 x (by simp [h𝒢, hx])
  have hz₂ : ∀ x ∈ h_step_4231, x ∈ z.A := fun x hx => h_step_50332 x (by simp [h𝒢, hx])
  rcases hfr F z hz₂ with hex | hfr
  · refine .inl (aux_lem_7501 (hlift 2 (by omega) _ le_rfl) ?_)
    rwa [show (fun i => z.val (P.x (T i))) = y ∘ T from funext fun i => (hzx (T i)).2] at hex
  obtain ⟨hy0, h_step_15536, h_step_43379, hg, aux_sym_7233, h_step_19602, hloc⟩ := hb F z hz₁
  rw [hzy] at hg hloc
  refine .inr ?_
  have aux_sym_1515 : (fun i => aeval y (p i)) = z.val q • fun i => z.val (f i) := by
    funext i
    have := (aux_sym_10227 z P.x (fun l => (hzx l).1) (p i)).2
    rw [hzy] at this
    rw [← this, ← hpq, aux_lem_585 z (h_step_50332 q (by simp [h𝒢])) (hz₁ _ (h_step_55065 i))]
    rfl
  by_cases h_step_50983 : z.val q = 0
  · exact aux_sym_6647 (by rw [aux_sym_1515, h_step_50983, zero_smul])
  rw [aux_sym_1515, logHeight_smul_eq_logHeight _ h_step_50983]
  have hy1 : y 0 = 1 := by
    have := hy (X 0 - 1) (by simp [P.x_zero])
    simpa [sub_eq_zero] using this
  have hS := hsum F (Fin n) (Fin P.n) (Fin N) (Fin (P.M + 1)) m k R (fun i => z.val (f i)) y
    (fun a => z.val (P.aux_sym_10671 (u a))) (fun a i => z.val (u a i)) (numberFieldPlaceAevalDef_2 P y) aux_sym_7233 h_step_19602
    hR hy0 (fun h => one_ne_zero (hy1.symm.trans (congrFun h 0))) h_step_15536 h_step_43379 (hfin hg) hloc
  have aux_sym_6822 : ∑ l : Fin m, aux_sym_5267 (fun β => z.val (P.aux_sym_10671 (u β)))
      (fun β i => z.val (u β i)) (aux_sym_7233 l) (h_step_19602 l) ≤ m * ((1 / (G g + 1) : ℝ) * logHeight y +
        G (G g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)) := by
    calc _ ≤ ∑ _l : Fin m, ((1 / (G g + 1) : ℝ) * logHeight y +
          G (G g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)) :=
          Finset.sum_le_sum fun l _ => by simpa [hzy] using hfr (aux_sym_7233 l) (h_step_19602 l)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hε := mul_le_mul_of_nonneg_right (aux_le_lem_1332 hG hm) hh
  have hC : ((m * G (G g + finrank ℚ F) + (m + 2) * R : ℕ) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast aux_le_lem_15 hGG' hm (hnR.trans' (by omega))
  push_cast at hC
  have h_step_33487 : Real.log R ≤ R := (Real.log_le_sub_one_of_pos (by exact_mod_cast hR)).trans
    (by linarith)
  have hD1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_step_32086 : (0 : ℝ) ≤ m * G (G g + finrank ℚ F) := by positivity
  have ha : (m : ℝ) * G (G g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ≤
      m * G (G g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) * finrank ℚ F :=
    le_mul_of_one_le_right (mul_nonneg h_step_32086 (by linarith)) hD1
  have hb : ((m : ℝ) + 2) * finrank ℚ F * Real.log R ≤
      ((m : ℝ) + 2) * R * (1 + Real.log |(discr F : ℝ)|) * finrank ℚ F := by
    have : Real.log R ≤ R * (1 + Real.log |(discr F : ℝ)|) :=
      h_step_33487.trans (le_mul_of_one_le_right (by positivity) hL)
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ (m + 2) * finrank ℚ F)]
  have hc := mul_le_mul_of_nonneg_right hC
    (by positivity : (0 : ℝ) ≤ (1 + Real.log |(discr F : ℝ)|) * finrank ℚ F)
  rw [aux_sym_6778, div_le_iff₀ hD]
  have e : ∀ S : ℝ, (m * (S / finrank ℚ F) + (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
      G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)) * finrank ℚ F = m * S +
      (k + 1 / (g + 1) : ℝ) * logHeight y +
        G' (g + finrank ℚ F) * ((1 + Real.log |(discr F : ℝ)|) * finrank ℚ F) := fun S => by
    field_simp
  rw [e]
  nlinarith

end aux_sym_5167.V.aux_sym_7037.aux_sym_8946
