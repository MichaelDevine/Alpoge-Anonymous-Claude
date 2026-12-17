module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace22

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_6479.aux_sym_340.AuxNs2438
open NumberField Module aux_sym_4157 Filter Height

theorem aux_sym_6400 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {y : K} (h : y ∈ z.A) :
    z.val y = z.φ ⟨y, h⟩ := dif_pos h

theorem aux_lem_319 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) : z.val 1 = 1 := by
  rw [aux_sym_6400 z (one_mem z.A)]
  exact map_one z.φ

theorem aux_lem_530 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [aux_sym_6400 z (add_mem hx hy), aux_sym_6400 z hx, aux_sym_6400 z hy]
  exact map_add z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem aux_lem_585 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [aux_sym_6400 z (mul_mem hx hy), aux_sym_6400 z hx, aux_sym_6400 z hy]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem of_intermediate_field_lem_32 {K : Type} [Field K] [CharZero K] {M : ℕ} (x : Fin M → K)
    (h : IntermediateField.adjoin ℚ (Set.range x) = ⊤) : Countable K := by
  haveI : Countable (MvPolynomial (Fin M) ℚ) :=
    inferInstanceAs (Countable (AddMonoidAlgebra ℚ (Fin M →₀ ℕ)))
  have hs : Function.Surjective fun p : MvPolynomial (Fin M) ℚ × MvPolynomial (Fin M) ℚ =>
      MvPolynomial.aeval x p.1 / MvPolynomial.aeval x p.2 := by
    intro y
    have hy : y ∈ IntermediateField.adjoin ℚ (Set.range x) := h ▸ IntermediateField.mem_top
    obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hy
    rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
    obtain ⟨p, rfl⟩ := hr
    obtain ⟨q, rfl⟩ := hs
    exact ⟨(p, q), rfl⟩
  exact hs.countable

theorem finrank_eq_lem_6 {F : Type} [Field F] [NumberField F] (x : F) : logHeight₁ x = finrank ℚ F * ht x := by
  have h : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  unfold ht
  field_simp

end aux_sym_5167.V.aux_sym_6479.aux_sym_340.AuxNs2438

namespace aux_sym_5167.V.aux_sym_6479.aux_sym_340
open NumberField Module aux_sym_4157 Filter Height AuxNs2438

theorem AuxNs2192 : AuxNs2438 := by
  classical
  intro h_step_43278 aux_sym_1515 aux_sym_8683 h_step_40667 hle hno d
  unfold numberFieldFinrankFinsetDef_17
  intro P B _ u hu h_step_4656 ε hε
  by_contra hcon
  have key : ∀ (G : Finset P.K) (C : ℝ), ∃ (F : Type) (_ : Field F) (_ : NumberField F) (z : AuxStruct13 P.K F)
      (a : InfinitePlace F → B) (b : FinitePlace F → B), finrank ℚ F = d ∧ (∀ g ∈ G, g ∈ z.A) ∧
      ε * logHeight (fun k => z.val (P.x k)) + (Real.log |(discr F : ℝ)| + C) <
        aux_sym_5267 (fun β => z.val (P.aux_sym_10671 (u β))) (fun β k => z.val (u β k)) a b := by
    intro G C
    by_contra h
    refine hcon ⟨G, fun d' hd' => ⟨C, fun F _ _ hF z hG _ a b => ?_⟩⟩
    rw [Set.mem_singleton_iff] at hd'
    exact not_lt.mp fun hlt => h ⟨F, _, _, z, a, b, hF.trans hd', hG, hlt⟩
  haveI := of_intermediate_field_lem_32 P.x P.intermediate_field_fld_3
  obtain ⟨e, he⟩ := exists_surjective_nat P.K
  choose F instF h_step_34633 z a b aux_sym_8921 hG h_step_34892 using fun i : ℕ => key ((Finset.range (i + 1)).image e) i
  have hd : 0 < d := by
    rw [← aux_sym_8921 0]
    exact Module.finrank_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hmem : ∀ y, ∀ᶠ i in (U : Filter ℕ), y ∈ (z i).A := by
    intro y
    obtain ⟨k, rfl⟩ := he y
    exact ((eventually_ge_atTop k).mono fun i hi => hG i _
      (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)))).filter_mono hU
  have hsub : ∀ S : Finset P.K, ∀ᶠ i in (U : Filter ℕ), ∀ g ∈ S, g ∈ (z i).A := fun S =>
    (eventually_all_finset S).2 fun g _ => hmem g
  let J : ℕ → ℝ := fun i => logHeight fun k => (z i).val (P.x k)
  have h_step_35628 : ∀ i, 0 ≤ J i := fun i => logHeight_nonneg _
  have hcs : ∀ i, ∑ k, ht ((z i).val (P.x k)) ≤ ((P.M : ℝ) + 1) * (J i / d) := by
    intro i
    have h0 : (fun k => (z i).val (P.x k)) 0 = 1 := by
      simp only [P.x_zero]
      exact aux_lem_319 _
    calc ∑ k, ht ((z i).val (P.x k)) ≤ ∑ _k : Fin (P.M + 1), J i / d := Finset.sum_le_sum fun k _ => by
          unfold ht
          rw [aux_sym_8921 i]
          gcongr
          exact h_step_40667 (F i) P.M (fun k => (z i).val (P.x k)) h0 k
      _ = ((P.M : ℝ) + 1) * (J i / d) := by simp
  have h_step_3492 : ∀ y : P.K, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ i in (U : Filter ℕ), ht ((z i).val y) ≤ C * (1 + ((P.M : ℝ) + 1) * (J i / d)) := by
    intro y
    obtain ⟨G, C, hC, aux_sym_1388⟩ := aux_sym_8683 P.K (Fin (P.M + 1)) P.x {y} (by
      intro f _
      rw [P.intermediate_field_fld_3]
      exact IntermediateField.mem_top)
    refine ⟨C, hC, (hsub G).mono fun i hi => ?_⟩
    exact (aux_sym_1388 (F i) (z i) hi y (Finset.mem_singleton_self y)).trans
      (mul_le_mul_of_nonneg_left (by linarith [hcs i]) hC)
  have hD : ∀ i, 0 ≤ Real.log |(discr (F i) : ℝ)| := fun i =>
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero (F i)))
  obtain ⟨G, C, hC, aux_sym_1388⟩ := aux_sym_8683 P.K (Fin (P.M + 1)) P.x (Finset.univ.image fun β => P.aux_sym_10671 (u β)) (by
    intro f _
    rw [P.intermediate_field_fld_3]
    exact IntermediateField.mem_top)
  have aux_sym_8976 : ∀ᶠ i in (U : Filter ℕ),
      ((i : ℕ) : ℝ) < Fintype.card B * (C * d + C * ((P.M : ℝ) + 1) * J i) := by
    filter_upwards [hsub G] with i hi
    have aux_sym_6822 := hle (F i) B (Fin P.n) (fun β => (z i).val (P.aux_sym_10671 (u β)))
      (fun β k => (z i).val (u β k)) (a i) (b i)
    have hb : ∀ β, logHeight₁ ((z i).val (P.aux_sym_10671 (u β))) ≤
        d * (C * (1 + ((P.M : ℝ) + 1) * (J i / d))) := by
      intro β
      rw [finrank_eq_lem_6, aux_sym_8921 i]
      exact mul_le_mul_of_nonneg_left ((aux_sym_1388 (F i) (z i) hi _
        (Finset.mem_image_of_mem _ (Finset.mem_univ β))).trans
        (mul_le_mul_of_nonneg_left (by linarith [hcs i]) hC)) (Nat.cast_nonneg d)
    have hsum := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => hb β
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have e1 : (d : ℝ) * (C * (1 + ((P.M : ℝ) + 1) * (J i / d))) = C * d + C * ((P.M : ℝ) + 1) * J i := by
      field_simp
    rw [e1] at hsum
    have := h_step_34892 i
    have h_step_25043 : 0 ≤ ε * J i := mul_nonneg hε.le (h_step_35628 i)
    have := hD i
    linarith
  have aux_sym_5952 : Tendsto J (U : Filter ℕ) atTop := by
    rw [tendsto_atTop]
    intro R
    have hK : 0 ≤ (Fintype.card B : ℝ) * C * ((P.M : ℝ) + 1) := by positivity
    filter_upwards [aux_sym_8976, (eventually_ge_atTop
      ⌈(Fintype.card B : ℝ) * (C * d) + ((Fintype.card B : ℝ) * C * ((P.M : ℝ) + 1) + 1) * R⌉₊).filter_mono hU]
      with i hi hi'
    have h1 : (Fintype.card B : ℝ) * (C * d) + ((Fintype.card B : ℝ) * C * ((P.M : ℝ) + 1) + 1) * R ≤ i :=
      (Nat.le_ceil _).trans (by exact_mod_cast hi')
    have h2 : ((Fintype.card B : ℝ) * C * ((P.M : ℝ) + 1) + 1) * R <
        ((Fintype.card B : ℝ) * C * ((P.M : ℝ) + 1) + 1) * J i := by
      nlinarith [h_step_35628 i]
    exact (lt_of_mul_lt_mul_left h2 (by positivity)).le
  obtain ⟨𝔸⟩ := h_step_43278 U J F aux_sym_5952
  obtain ⟨-, -, -, -, hinj, -⟩ := aux_sym_1515 U J F 𝔸
  have hι : ∀ y : P.K, ∃ t : 𝔸.L, ∀ᶠ i in (U : Filter ℕ), 𝔸.val i t = (z i).val y := by
    intro y
    obtain ⟨C, hC, h_step_5525⟩ := h_step_3492 y
    refine 𝔸.complete (fun i => (z i).val y) (C * (1 + ((P.M : ℝ) + 1) / d)) ?_
    filter_upwards [h_step_5525, aux_sym_5952.eventually_ge_atTop 1] with i h1 h2
    calc ht ((z i).val y) ≤ C * (1 + ((P.M : ℝ) + 1) * (J i / d)) := h1
      _ ≤ C * (J i + ((P.M : ℝ) + 1) * (J i / d)) := by gcongr
      _ = C * (1 + ((P.M : ℝ) + 1) / d) * J i := by ring
  choose ringHomDef_91 h_step_358 using hι
  have h1 : ringHomDef_91 1 = 1 := hinj _ _ (by
    filter_upwards [h_step_358 1, 𝔸.val_one] with i h h'
    rw [h, h', aux_lem_319])
  have hmul : ∀ y y', ringHomDef_91 (y * y') = ringHomDef_91 y * ringHomDef_91 y' := fun y y' => hinj _ _ (by
    filter_upwards [h_step_358 (y * y'), h_step_358 y, h_step_358 y', 𝔸.val_mul (ringHomDef_91 y) (ringHomDef_91 y'), hmem y, hmem y']
      with i h hy hy' hm my h_step_470
    rw [h, hm, hy, hy', aux_lem_585 _ my h_step_470])
  have aux_sym_1264 : ∀ y y', ringHomDef_91 (y + y') = ringHomDef_91 y + ringHomDef_91 y' := fun y y' => hinj _ _ (by
    filter_upwards [h_step_358 (y + y'), h_step_358 y, h_step_358 y', 𝔸.val_add (ringHomDef_91 y) (ringHomDef_91 y'), hmem y, hmem y']
      with i h hy hy' hm my h_step_470
    rw [h, hm, hy, hy', aux_lem_530 _ my h_step_470])
  have h0 : ringHomDef_91 0 = 0 := by
    have h := aux_sym_1264 0 0
    rw [add_zero] at h
    linear_combination -h
  let ι : P.K →+* 𝔸.L :=
    { toFun := ringHomDef_91, map_one' := h1, map_mul' := hmul, map_zero' := h0, map_add' := aux_sym_1264 }
  let 𝒰 : AuxNs296.AuxNs100 P := { B := B, u := u, ne_zero := hu, aux_sym_3190 := h_step_4656 }
  have hj : ∀ᶠ i in (U : Filter ℕ), ∀ β, 𝔸.val i (ringHomDef_91 (P.aux_sym_10671 (u β))) = (z i).val (P.aux_sym_10671 (u β)) :=
    eventually_all.2 fun β => h_step_358 _
  have hu' : ∀ᶠ i in (U : Filter ℕ), ∀ β k, 𝔸.val i (ringHomDef_91 (u β k)) = (z i).val (u β k) :=
    eventually_all.2 fun β => eventually_all.2 fun k => h_step_358 _
  have aux_sym_9646 : ∀ᶠ i in (U : Filter ℕ), ∃ a b, ε * J i + Real.log |(discr (F i) : ℝ)| <
      aux_sym_5267 (fun β => 𝔸.val i (ι (P.aux_sym_10671 (𝒰.u β)))) (fun β k => 𝔸.val i (ι (𝒰.u β k))) a b := by
    filter_upwards [hj, hu'] with i e1 e2
    refine ⟨a i, b i, ?_⟩
    have f1 : (fun β => 𝔸.val i (ι (P.aux_sym_10671 (𝒰.u β)))) = fun β => (z i).val (P.aux_sym_10671 (u β)) :=
      funext e1
    have f2 : (fun β k => 𝔸.val i (ι (𝒰.u β k))) = fun β k => (z i).val (u β k) :=
      funext fun β => funext (e2 β)
    rw [f1, f2]
    have := h_step_34892 i
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  exact (hno P 𝒰 d ε hε).elim
    { U := U, J := J, tendsto := aux_sym_5952, F := F, degree := aux_sym_8921, 𝔸 := 𝔸, ι := ι, aux_sym_9646 := aux_sym_9646 }

end aux_sym_5167.V.aux_sym_6479.aux_sym_340
