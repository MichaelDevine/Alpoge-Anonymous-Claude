import Proofs.CoreArithmetic.LinearRecurrenceNs140CoreArithmeticEqPart7
import Proofs.LinearRecurrence.LinearRecurrenceNs134ContEq266

noncomputable section

open Set Filter Topology Polynomial Equiv Complex Real

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs140

open LinearRecurrenceNs134

variable {k d : ℕ}

section Frame

variable (hI : IsContSeparableNormExistsPred) (hP : CoreArithmeticStruct388) (hk : 0 < k)

private def linearRecurrenceDef_230 : Plane k d → ℝ := (hI k d hk).choose

private def contDef_22 : Plane k d × ℂ → ℂ := (hI k d hk).choose_spec.choose

private theorem cont_separable_norm_ne_zero_lem : Continuous (linearRecurrenceDef_230 hI hk (d := d)) ∧
    ContinuousOn (contDef_22 hI hk) {w : Plane k d × ℂ | linearRecurrenceDef_230 hI hk w.1 < ‖w.2‖} ∧
    ∀ (u : Plane k d) t, linearRecurrenceDef_230 hI hk u < ‖t‖ → t ≠ 0 ∧ (u.F (t ^ k)).Separable ∧
      BijOn (fun t' => contDef_22 hI hk (u, t')) {t' | t' ^ k = t ^ k} ((u.F (t ^ k)).rootSet ℂ) :=
  (hI k d hk).choose_spec.choose_spec

private def IsAbsLePred178 (u : Plane k d) : ℝ := (|linearRecurrenceDef_230 hI hk u| + 1) ^ k

private theorem cont_le_lem_2 (u : Plane k d) : 1 ≤ IsAbsLePred178 hI hk u :=
  one_le_pow₀ (by linarith [abs_nonneg (linearRecurrenceDef_230 hI hk u)])

private theorem cont_separable_norm_le_lem : Continuous (IsAbsLePred178 hI hk (d := d)) :=
  (((cont_separable_norm_ne_zero_lem hI hk).1.abs).add continuous_const).pow k

private theorem separable_prop_of_norm_lem_2 {u : Plane k d} {t T : ℂ} (ht : t ^ k = T)
    (hT : IsAbsLePred178 hI hk u ≤ ‖T‖) : (u.F T).Separable ∧ (u.F T).IsRoot (contDef_22 hI hk (u, t)) := by
  obtain ⟨-, hsep, hbij⟩ := (cont_separable_norm_ne_zero_lem hI hk).2.2 u t (norm_lt_of_abs_lem_2 hk ht hT)
  subst ht
  refine ⟨hsep, ?_⟩
  have hmem := hbij.mapsTo (show t ∈ {t' | t' ^ k = t ^ k} from rfl)
  rw [mem_rootSet] at hmem
  simpa [aeval_def] using hmem.2

private theorem linear_recurrence_eq_of_norm_lem {u : Plane k d} {t t' T : ℂ} (ht : t ^ k = T) (ht' : t' ^ k = T)
    (hT : IsAbsLePred178 hI hk u ≤ ‖T‖) (h : contDef_22 hI hk (u, t) = contDef_22 hI hk (u, t')) : t = t' := by
  obtain ⟨-, -, hbij⟩ := (cont_separable_norm_ne_zero_lem hI hk).2.2 u t (norm_lt_of_abs_lem_2 hk ht hT)
  exact hbij.injOn (show t ∈ {t'' | t'' ^ k = t ^ k} from rfl)
    (show t' ∈ {t'' | t'' ^ k = t ^ k} by simp [ht, ht']) h

private theorem separable_prop_of_norm_lem {u : Plane k d} {T : ℂ} (hT : IsAbsLePred178 hI hk u ≤ ‖T‖) :
    (u.F T).Separable := by
  have val_fld_2864 : T ≠ 0 := by
    rintro rfl; have := cont_le_lem_2 hI hk u; simp at hT; linarith
  exact (separable_prop_of_norm_lem_2 hI hk (t := IsLinearRecurrenceLtPred8 k 0 (log T)) (by rw [linear_recurrence_ne_zero_lem hk, exp_log val_fld_2864]) hT).1

private theorem cont_eq_of_norm_lem {X : Type*} [TopologicalSpace X] {s : Set X}
    {u : X → Plane k d} {t T : X → ℂ} (hu : ContinuousOn u s) (ht : ContinuousOn t s)
    (deriv_coeff_nat_deg_le_lem_6 : ∀ x ∈ s, t x ^ k = T x) (hT : ∀ x ∈ s, IsAbsLePred178 hI hk (u x) ≤ ‖T x‖) :
    ContinuousOn (fun x => contDef_22 hI hk (u x, t x)) s :=
  (cont_separable_norm_ne_zero_lem hI hk).2.1.comp (hu.prodMk ht) fun x hx => norm_lt_of_abs_lem_2 hk (deriv_coeff_nat_deg_le_lem_6 x hx) (hT x hx)

private def IsAbsEventuallyPred12 (k d : ℕ) : Set (Plane k d × ℝ × ℝ) := {q | ∀ t, MatrixLinearNs2330 q.1 q.2.1 t}

include hP hk in
private theorem linear_recurrence_eventually_lem_18 {u : Plane k d} {a : ℝ} (h : ∀ t, MatrixLinearNs2330 u a t) :
    ∀ᶠ w in 𝓝 (u, a), ∀ t, MatrixLinearNs2330 w.1 w.2 t := by
  obtain ⟨ρ, hρ⟩ := ((hP k d hk).2.2 u).2.2.1
  have hopen : IsOpen {w : Plane k d × ℂ | (w.1.F w.2).Separable} := (hP k d hk).2.1
  let m : (Plane k d × ℝ) × ℝ → Plane k d × ℂ := fun z => (z.1.1, (⟨z.1.2, z.2⟩ : ℂ))
  have artin_galois_eq_lem_782 : Continuous m := by
    refine continuous_fst.fst.prodMk ?_
    exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_fst.snd.prodMk continuous_snd)
  have h1 : ∀ᶠ w in 𝓝 (u, a), ∀ t ∈ Icc (-(|ρ| + 1)) (|ρ| + 1), MatrixLinearNs2330 w.1 w.2 t := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have hm : m ⁻¹' {w : Plane k d × ℂ | (w.1.F w.2).Separable} ∈ 𝓝 ((u, a), t) :=
      artin_galois_eq_lem_782.continuousAt.preimage_mem_nhds (hopen.mem_nhds (h t))
    filter_upwards [hm] with z hz
    exact hz
  have h2 : ∀ᶠ w in 𝓝 (u, a), ∀ T : ℂ, ρ < ‖T‖ → (w.1.F T).Separable :=
    (continuous_fst.continuousAt (x := (u, a))).eventually hρ
  filter_upwards [h1, h2] with w hw1 core_arithmetic_exists_lem_718 t
  by_cases ht : t ∈ Icc (-(|ρ| + 1)) (|ρ| + 1)
  · exact hw1 t ht
  · have ht' : |ρ| + 1 < |t| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with ht | ht
      · exact lt_abs.mpr (Or.inr (by linarith))
      · exact lt_abs.mpr (Or.inl ht)
    have core_arithmetic_eq_of_has_deriv_lem := Complex.abs_im_le_norm (⟨w.2, t⟩ : ℂ)
    exact core_arithmetic_exists_lem_718 _ (by simp only at core_arithmetic_eq_of_has_deriv_lem; linarith [le_abs_self ρ])

include hP hk in
private theorem linear_recurrence_eq_lem_22 : IsOpen (IsAbsEventuallyPred12 k d) := by
  refine isOpen_iff_mem_nhds.2 fun q hq => ?_
  exact (continuous_fst.prodMk continuous_snd.fst).continuousAt.eventually
    (linear_recurrence_eventually_lem_18 hP hk (u := q.1) (a := q.2.1) hq)

private def depth (u : Plane k d) (h : ℝ) : ℝ := min h (-IsAbsLePred178 hI hk u)

private def tac_step_30 (z : unitInterval × IsAbsEventuallyPred12 k d) : Plane k d × ℂ :=
  (z.2.1.1, ⟨z.2.1.2.1, depth hI hk z.2.1.1 z.2.1.2.2 +
    (z.1 : ℝ) * (z.2.1.2.2 - depth hI hk z.2.1.1 z.2.1.2.2)⟩)

private theorem cont_eq_lem_276 : Continuous (tac_step_30 hI hk (d := d)) := by
  have hf := cont_separable_norm_le_lem hI hk (d := d)
  have core_arithmetic_eq_lem_15176 : Continuous fun z : unitInterval × IsAbsEventuallyPred12 k d => z.2.1 :=
    continuous_subtype_val.comp continuous_snd
  have h1 : Continuous fun z : unitInterval × IsAbsEventuallyPred12 k d => z.2.1.2.2 := core_arithmetic_eq_lem_15176.snd.snd
  have h2 : Continuous fun z : unitInterval × IsAbsEventuallyPred12 k d => -IsAbsLePred178 hI hk z.2.1.1 :=
    (hf.comp core_arithmetic_eq_lem_15176.fst).neg
  unfold tac_step_30 depth
  exact core_arithmetic_eq_lem_15176.fst.prodMk (cont_eq_lem_266 core_arithmetic_eq_lem_15176.snd.fst
    ((h1.min h2).add ((continuous_subtype_val.comp continuous_fst).mul (h1.sub (h1.min h2)))))

private theorem separable_prop_lem_22 (z : unitInterval × IsAbsEventuallyPred12 k d) :
    ((tac_step_30 hI hk z).1.F (tac_step_30 hI hk z).2).Separable :=
  z.2.2 _

private def IsLinearRecurrenceLePred6 (j : Fin k) (q : IsAbsEventuallyPred12 k d) : ℂ :=
  contDef_22 hI hk (q.1.1, IsLinearRecurrenceLtPred8 k j (log ⟨q.1.2.1, depth hI hk q.1.1 q.1.2.2⟩))

private theorem log_le_lem_12 (u : Plane k d) (h : ℝ) : depth hI hk u h ≤ -IsAbsLePred178 hI hk u :=
  min_le_right _ _
private theorem norm_le_lem_24 (u : Plane k d) (a h : ℝ) :
    (⟨a, depth hI hk u h⟩ : ℂ) ∈ slitPlane ∧ IsAbsLePred178 hI hk u ≤ ‖(⟨a, depth hI hk u h⟩ : ℂ)‖ := by
  have h1 := log_le_lem_12 hI hk u h
  have h2 := cont_le_lem_2 hI hk u
  refine ⟨Or.inr (by simp only; linarith), ?_⟩
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  simp only
  rw [abs_of_neg (by linarith)]
  linarith
private theorem cont_eq_lem_38 (j : Fin k) : Continuous (IsLinearRecurrenceLePred6 hI hk (d := d) j) := by
  have core_arithmetic_eq_lem_15176 : Continuous fun q : IsAbsEventuallyPred12 k d => q.1 := continuous_subtype_val
  have hT : Continuous fun q : IsAbsEventuallyPred12 k d => (⟨q.1.2.1, depth hI hk q.1.1 q.1.2.2⟩ : ℂ) :=
    cont_eq_lem_266 core_arithmetic_eq_lem_15176.snd.fst (core_arithmetic_eq_lem_15176.snd.snd.min ((cont_separable_norm_le_lem hI hk).comp core_arithmetic_eq_lem_15176.fst).neg)
  have hL : Continuous fun q : IsAbsEventuallyPred12 k d => log ⟨q.1.2.1, depth hI hk q.1.1 q.1.2.2⟩ :=
    continuous_iff_continuousAt.2 fun q =>
      hT.continuousAt.clog (norm_le_lem_24 hI hk q.1.1 q.1.2.1 q.1.2.2).1
  rw [← continuousOn_univ]
  refine cont_eq_of_norm_lem hI hk (T := fun q : IsAbsEventuallyPred12 k d => (⟨q.1.2.1, depth hI hk q.1.1 q.1.2.2⟩ : ℂ))
    core_arithmetic_eq_lem_15176.fst.continuousOn ((cont_lt_lem_6 _).comp hL).continuousOn
    (fun q _ => ?_) (fun q _ => (norm_le_lem_24 hI hk q.1.1 q.1.2.1 q.1.2.2).2)
  rw [linear_recurrence_ne_zero_lem hk, exp_log (slitPlane_ne_zero (norm_le_lem_24 hI hk q.1.1 q.1.2.1 q.1.2.2).1)]

private theorem linear_recurrence_prop_lem_168 (j : Fin k) (q : IsAbsEventuallyPred12 k d) :
    ((tac_step_30 hI hk (0, q)).1.F (tac_step_30 hI hk (0, q)).2).IsRoot (IsLinearRecurrenceLePred6 hI hk j q) := by
  have hT : (tac_step_30 hI hk (0, q)).2 = ⟨q.1.2.1, depth hI hk q.1.1 q.1.2.2⟩ :=
    Complex.ext rfl (by simp [tac_step_30])
  have sp := norm_le_lem_24 hI hk q.1.1 q.1.2.1 q.1.2.2
  rw [hT]
  exact (separable_prop_of_norm_lem_2 hI hk ((linear_recurrence_ne_zero_lem hk _ _).trans (exp_log (slitPlane_ne_zero sp.1))) sp.2).2

include hP in
private theorem cont_eq_lem_130 (j : Fin k) :
    ∃ G : unitInterval × IsAbsEventuallyPred12 k d → ℂ, Continuous G ∧
      (∀ z, ((tac_step_30 hI hk z).1.F (tac_step_30 hI hk z).2).IsRoot (G z)) ∧
      ∀ q, G (0, q) = IsLinearRecurrenceLePred6 hI hk j q :=
  cont_eq_of_separable_lem hP hk _ _ (cont_eq_lem_276 hI hk) (cont_eq_lem_38 hI hk j)
    (separable_prop_lem_22 hI hk) (linear_recurrence_prop_lem_168 hI hk j)

include hP in
private def linearRecurrenceDef_154 (j : Fin k) : unitInterval × IsAbsEventuallyPred12 k d → ℂ :=
  (cont_eq_lem_130 hI hP hk j).choose

open scoped Classical in
private def linearRecurrenceDef_96 (j : Fin k) (q : Plane k d × ℝ × ℝ) : ℂ :=
  if hq : q ∈ IsAbsEventuallyPred12 k d then linearRecurrenceDef_154 hI hP hk j (1, ⟨q, hq⟩) else 0

private theorem linear_recurrence_eq_lem_204 (q : Plane k d × ℝ × ℝ) (hq : q ∈ IsAbsEventuallyPred12 k d) :
    tac_step_30 hI hk (1, ⟨q, hq⟩) = (q.1, ⟨q.2.1, q.2.2⟩) :=
  Prod.ext rfl (Complex.ext rfl (by simp [tac_step_30]))
private theorem linear_recurrence_prop_lem_96 (j : Fin k) {q : Plane k d × ℝ × ℝ} (hq : q ∈ IsAbsEventuallyPred12 k d) :
    (q.1.F ⟨q.2.1, q.2.2⟩).IsRoot (linearRecurrenceDef_96 hI hP hk j q) := by
  have hs := (cont_eq_lem_130 hI hP hk (d := d) j).choose_spec.2.1 (1, ⟨q, hq⟩)
  rw [linear_recurrence_eq_lem_204 hI hk q hq] at hs
  simp only [linearRecurrenceDef_96, hq, ↓reduceDIte]
  exact hs

private theorem linear_recurrence_eq_of_cont_lem_10 (j : Fin k) {q : Plane k d × ℝ × ℝ} (hq : q ∈ IsAbsEventuallyPred12 k d)
    (g : unitInterval → ℂ) (hg : Continuous g)
    (hr : ∀ s, ((tac_step_30 hI hk (s, ⟨q, hq⟩)).1.F (tac_step_30 hI hk (s, ⟨q, hq⟩)).2).IsRoot (g s))
    (h₀ : g 0 = IsLinearRecurrenceLePred6 hI hk j ⟨q, hq⟩) : linearRecurrenceDef_96 hI hP hk j q = g 1 := by
  have hs := (cont_eq_lem_130 hI hP hk (d := d) j).choose_spec
  have := linear_recurrence_eq_of_cont_separable_lem hP hk (A := unitInterval) (c := fun s => tac_step_30 hI hk (s, ⟨q, hq⟩))
    (g₁ := fun s => linearRecurrenceDef_154 hI hP hk j (s, ⟨q, hq⟩)) (g₂ := g)
    ((cont_eq_lem_276 hI hk).comp (Continuous.prodMk_left _)) (hs.1.comp (Continuous.prodMk_left _)) hg
    (fun s => separable_prop_lem_22 hI hk _) (fun s => hs.2.1 _) hr (x₀ := 0) ((hs.2.2 _).trans h₀.symm)
  simp only [linearRecurrenceDef_96, hq, ↓reduceDIte]
  exact congrFun this 1

private theorem inj_eq_lem_512 {q : Plane k d × ℝ × ℝ} (hq : q ∈ IsAbsEventuallyPred12 k d) :
    Function.Injective fun j => linearRecurrenceDef_96 hI hP hk j q := by
  intro j j' h
  simp only [linearRecurrenceDef_96, hq, ↓reduceDIte] at h
  have hs := (cont_eq_lem_130 hI hP hk (d := d) j).choose_spec
  have hs' := (cont_eq_lem_130 hI hP hk (d := d) j').choose_spec
  have := linear_recurrence_eq_of_cont_separable_lem hP hk (A := unitInterval) (c := fun s => tac_step_30 hI hk (s, ⟨q, hq⟩))
    (g₁ := fun s => linearRecurrenceDef_154 hI hP hk j (s, ⟨q, hq⟩))
    (g₂ := fun s => linearRecurrenceDef_154 hI hP hk j' (s, ⟨q, hq⟩))
    ((cont_eq_lem_276 hI hk).comp (Continuous.prodMk_left _)) (hs.1.comp (Continuous.prodMk_left _))
    (hs'.1.comp (Continuous.prodMk_left _))
    (fun s => separable_prop_lem_22 hI hk _) (fun s => hs.2.1 _) (fun s => hs'.2.1 _) (x₀ := 1) h
  have h0 : IsLinearRecurrenceLePred6 hI hk j ⟨q, hq⟩ = IsLinearRecurrenceLePred6 hI hk j' ⟨q, hq⟩ :=
    (hs.2.2 ⟨q, hq⟩).symm.trans ((congrFun this 0).trans (hs'.2.2 ⟨q, hq⟩))
  unfold IsLinearRecurrenceLePred6 at h0
  have sp := norm_le_lem_24 hI hk q.1 q.2.1 q.2.2
  have deriv_coeff_nat_deg_le_lem_6 : ∀ m : ℤ, IsLinearRecurrenceLtPred8 k m (log ⟨q.2.1, depth hI hk q.1 q.2.2⟩) ^ k =
      ⟨q.2.1, depth hI hk q.1 q.2.2⟩ := fun m =>
    (linear_recurrence_ne_zero_lem hk _ _).trans (exp_log (slitPlane_ne_zero sp.1))
  have hm := linear_recurrence_prop_lem_190 hk (linear_recurrence_eq_of_norm_lem hI hk (deriv_coeff_nat_deg_le_lem_6 _) (deriv_coeff_nat_deg_le_lem_6 _) sp.2 h0)
  have hj := j.2
  have hj' := j'.2
  unfold Int.ModEq at hm
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hj),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hj')] at hm
  exact Fin.ext (by exact_mod_cast hm)

private theorem linear_recurrence_eq_lem_104 {q : Plane k d × ℝ × ℝ} (hq : q ∈ IsAbsEventuallyPred12 k d) :
    BijOn (fun j => linearRecurrenceDef_96 hI hP hk j q) univ ((q.1.F ⟨q.2.1, q.2.2⟩).rootSet ℂ) := by
  have coeff_ne_zero_of_val_lem : q.1.F ⟨q.2.1, q.2.2⟩ ≠ 0 := (hq q.2.2).ne_zero
  have hmaps : MapsTo (fun j => linearRecurrenceDef_96 hI hP hk j q) univ ((q.1.F ⟨q.2.1, q.2.2⟩).rootSet ℂ) :=
    fun j _ => (mem_rootSet_of_ne coeff_ne_zero_of_val_lem).2 (by
      rw [coe_aeval_eq_eval]; exact linear_recurrence_prop_lem_96 hI hP hk j hq)
  have hinj := inj_eq_lem_512 hI hP hk hq
  refine ⟨hmaps, hinj.injOn, ?_⟩
  have IsPolyCoeffNatDegLePred6 : (q.1.F ⟨q.2.1, q.2.2⟩).natDegree = k := ((hP k d hk).2.2 q.1).1 _ |>.2
  have hcard : ((q.1.F ⟨q.2.1, q.2.2⟩).rootSet ℂ).ncard ≤ k := by
    have : ((q.1.F ⟨q.2.1, q.2.2⟩).rootSet ℂ).ncard = (q.1.F ⟨q.2.1, q.2.2⟩).natDegree := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
        card_rootSet_eq_natDegree (hq q.2.2) (IsAlgClosed.splits _)]
    exact (this.trans IsPolyCoeffNatDegLePred6).le
  have := Set.eq_of_subset_of_ncard_le (image_subset_iff.2 hmaps) (by
    rw [ncard_image_of_injective _ hinj, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact hcard) (rootSet_finite _ _)
  intro y hy
  rw [← this] at hy
  exact hy

private theorem cont_prop_lem_76 (j : Fin k) {q : Plane k d × ℝ × ℝ} (hq : q ∈ IsAbsEventuallyPred12 k d) :
    ContinuousAt (linearRecurrenceDef_96 hI hP hk j) q := by
  refine ContinuousOn.continuousAt ?_ ((linear_recurrence_eq_lem_22 (d := d) hP hk).mem_nhds hq)
  rw [continuousOn_iff_continuous_domRestrict]
  have hs := (cont_eq_lem_130 hI hP hk (d := d) j).choose_spec
  have : (IsAbsEventuallyPred12 k d).domRestrict (linearRecurrenceDef_96 hI hP hk j) = fun q' => linearRecurrenceDef_154 hI hP hk j (1, q') := by
    funext q'
    simp [linearRecurrenceDef_96, q'.2]
  rw [this]
  exact hs.1.comp (Continuous.prodMk_right 1)

private theorem linear_recurrence_eq_lem_528 (j : Fin k) {u : Plane k d} {x h : ℝ} (hx : ∀ t, MatrixLinearNs2330 u x t)
    (hh : h ≤ -IsAbsLePred178 hI hk u) :
    linearRecurrenceDef_96 hI hP hk j (u, x, h) = contDef_22 hI hk (u, IsLinearRecurrenceLtPred8 k j (log ⟨x, h⟩)) := by
  have hq : (u, x, h) ∈ IsAbsEventuallyPred12 k d := hx
  have hd : depth hI hk u h = h := min_eq_left hh
  have polynomial_rings_eq_lem_148 : ∀ s, tac_step_30 hI hk (s, ⟨(u, x, h), hq⟩) = tac_step_30 hI hk (0, ⟨(u, x, h), hq⟩) := by
    intro s; simp only [tac_step_30, hd, sub_self, mul_zero]
  rw [linear_recurrence_eq_of_cont_lem_10 hI hP hk j hq (fun _ => IsLinearRecurrenceLePred6 hI hk j ⟨(u, x, h), hq⟩) continuous_const
    (fun s => by rw [polynomial_rings_eq_lem_148 s]; exact linear_recurrence_prop_lem_168 hI hk j _) rfl]
  simp only [IsLinearRecurrenceLePred6, hd]

private theorem linear_recurrence_eq_lem_446 (j : Fin k) {u : Plane k d} {a h : ℝ} (ha : IsAbsLePred178 hI hk u ≤ a) :
    linearRecurrenceDef_96 hI hP hk j (u, a, h) = contDef_22 hI hk (u, IsLinearRecurrenceLtPred8 k j (log ⟨a, h⟩)) := by
  have h_norm_le_hyp_172 : ∀ t : ℝ, IsAbsLePred178 hI hk u ≤ ‖(⟨a, t⟩ : ℂ)‖ := fun t =>
    ha.trans ((le_abs_self a).trans (abs_re_le_norm ⟨a, t⟩))
  have hq : (u, a, h) ∈ IsAbsEventuallyPred12 k d := fun t => separable_prop_of_norm_lem hI hk (h_norm_le_hyp_172 t)
  have hpos : 0 < a := zero_lt_one.trans_le ((cont_le_lem_2 hI hk u).trans ha)
  set T : unitInterval → ℂ := fun s => (tac_step_30 hI hk (s, ⟨(u, a, h), hq⟩)).2 with hT
  have h_mem_hyp_1064 : Continuous T :=
    continuous_snd.comp ((cont_eq_lem_276 hI hk).comp (continuous_id.prodMk continuous_const))
  have h_mem_hyp_1360 : ∀ s, T s ∈ slitPlane := fun s => Or.inl hpos
  have val_fld_2864 : ∀ s, T s ≠ 0 := fun s => slitPlane_ne_zero (h_mem_hyp_1360 s)
  have hLc : Continuous fun s => IsLinearRecurrenceLtPred8 k j (log (T s)) :=
    (cont_lt_lem_6 _).comp
      (continuous_iff_continuousAt.2 fun s => (continuousAt_clog (h_mem_hyp_1360 s)).comp h_mem_hyp_1064.continuousAt)
  have deriv_coeff_nat_deg_le_lem_6 : ∀ s, IsLinearRecurrenceLtPred8 k j (log (T s)) ^ k = T s := fun s => by
    rw [linear_recurrence_ne_zero_lem hk, exp_log (val_fld_2864 s)]
  rw [linear_recurrence_eq_of_cont_lem_10 hI hP hk j hq (fun s => contDef_22 hI hk (u, IsLinearRecurrenceLtPred8 k j (log (T s))))
    (continuousOn_univ.1 (cont_eq_of_norm_lem hI hk continuousOn_const hLc.continuousOn
      (fun s _ => deriv_coeff_nat_deg_le_lem_6 s) (fun s _ => h_norm_le_hyp_172 _)))
    (fun s => (separable_prop_of_norm_lem_2 hI hk (deriv_coeff_nat_deg_le_lem_6 s) (h_norm_le_hyp_172 _)).2) (by simp [hT, tac_step_30, IsLinearRecurrenceLePred6])]
  simp [hT, tac_step_30]

private theorem linear_recurrence_eq_lem_554 (j : Fin k) {u : Plane k d} {a h : ℝ} (ha : IsAbsLePred178 hI hk u ≤ a)
    (hh : 0 < h) :
    linearRecurrenceDef_96 hI hP hk j (u, -a, h) = contDef_22 hI hk (u, IsLinearRecurrenceLtPred8 k (j - 1) (log ⟨-a, h⟩)) := by
  have h_norm_le_hyp_172 : ∀ t : ℝ, IsAbsLePred178 hI hk u ≤ ‖(⟨-a, t⟩ : ℂ)‖ := fun t =>
    ha.trans ((le_abs_self a).trans (by simpa using abs_re_le_norm (⟨-a, t⟩ : ℂ)))
  have hq : (u, -a, h) ∈ IsAbsEventuallyPred12 k d := fun t => separable_prop_of_norm_lem hI hk (h_norm_le_hyp_172 t)
  have hpos : 0 < a := zero_lt_one.trans_le ((cont_le_lem_2 hI hk u).trans ha)
  set T : unitInterval → ℂ := fun s => (tac_step_30 hI hk (s, ⟨(u, -a, h), hq⟩)).2 with hT
  have h_mem_hyp_1064 : Continuous T :=
    continuous_snd.comp ((cont_eq_lem_276 hI hk).comp (continuous_id.prodMk continuous_const))
  have h_mem_hyp_1360 : ∀ s, -T s ∈ slitPlane := fun s => Or.inl (by simp [hT, tac_step_30, hpos])
  have val_fld_2864 : ∀ s, T s ≠ 0 := fun s => neg_ne_zero.1 (slitPlane_ne_zero (h_mem_hyp_1360 s))
  have hLc : Continuous fun s => IsLinearRecurrenceLtPred8 k j (log (-T s) - π * I) :=
    (cont_lt_lem_6 _).comp ((continuous_iff_continuousAt.2 fun s =>
      ContinuousAt.comp (g := log) (f := fun s => -T s) (continuousAt_clog (h_mem_hyp_1360 s)) h_mem_hyp_1064.neg.continuousAt).sub continuous_const)
  have deriv_coeff_nat_deg_le_lem_6 : ∀ s, IsLinearRecurrenceLtPred8 k j (log (-T s) - π * I) ^ k = T s := fun s => by
    rw [linear_recurrence_ne_zero_lem hk, Complex.exp_sub, exp_log (neg_ne_zero.2 (val_fld_2864 s)), exp_pi_mul_I]
    ring
  have h_eq_hyp_5212 : depth hI hk u h < 0 :=
    (min_le_right _ _).trans_lt (by linarith [cont_le_lem_2 hI hk u])
  rw [linear_recurrence_eq_of_cont_lem_10 hI hP hk j hq (fun s => contDef_22 hI hk (u, IsLinearRecurrenceLtPred8 k j (log (-T s) - π * I)))
    (continuousOn_univ.1 (cont_eq_of_norm_lem hI hk continuousOn_const hLc.continuousOn
      (fun s _ => deriv_coeff_nat_deg_le_lem_6 s) (fun s _ => h_norm_le_hyp_172 _)))
    (fun s => (separable_prop_of_norm_lem_2 hI hk (deriv_coeff_nat_deg_le_lem_6 s) (h_norm_le_hyp_172 _)).2)]
  · have h1 : T 1 = ⟨-a, h⟩ := by simp [hT, tac_step_30]
    simp only [h1]
    rw [norm_abs_le_lem_24 (T := ⟨-a,         h⟩) hh, linear_recurrence_eq_lem_566]
  · have h0 : T 0 = ⟨-a, depth hI hk u h⟩ := by simp [hT, tac_step_30]
    simp only [h0]
    rw [linear_recurrence_lt_lem (T := ⟨-a, depth hI hk           u h⟩) h_eq_hyp_5212]
    rfl
private def IsContExistsPred14 (u : Plane k d) (a b h : ℝ) (σ : Perm (Fin k)) : Prop :=
  ∀ j, ∃ η : ℝ → ℂ, ContinuousOn η (Icc a b) ∧ (∀ x ∈ Icc a b, (u.F ⟨x, h⟩).IsRoot (η x)) ∧
    η a = linearRecurrenceDef_96 hI hP hk j (u, a, h) ∧ η b = linearRecurrenceDef_96 hI hP hk (σ j) (u, b, h)

private theorem linear_recurrence_exists_lem_114 {u : Plane k d} {a b h : ℝ} (hA : ConvexMeasureNs1540 u a b h) :
    ∃ σ, IsContExistsPred14 hI hP hk u a b h σ := by
  classical
  have hla : (u, a, h) ∈ IsAbsEventuallyPred12 k d := fun t => (hA.2.1 t).1
  have hlb : (u, b, h) ∈ IsAbsEventuallyPred12 k d := fun t => (hA.2.1 t).2
  have hc : Continuous fun x : ℝ => (u, (⟨x, h⟩ : ℂ)) := continuous_const.prodMk (cont_eq_lem_266 continuous_id continuous_const)
  have key : ∀ j, ∃ η : ℝ → ℂ, ContinuousOn η (Icc a b) ∧
      (∀ x ∈ Icc a b, (u.F ⟨x, h⟩).IsRoot (η x)) ∧ η a = linearRecurrenceDef_96 hI hP hk j (u, a, h) := by
    intro j
    have hmem : ∀ s : unitInterval, a + (s : ℝ) * (b - a) ∈ Icc a b := fun s =>
      ⟨le_add_of_nonneg_right (mul_nonneg s.2.1 (sub_nonneg.2 hA.1)), by
        nlinarith [s.2.1, s.2.2, sub_nonneg.2 hA.1]⟩
    obtain ⟨G, hG, h_mem_hyp_3442, h_ne_zero_hyp_1506⟩ := cont_eq_of_separable_lem hP hk (A := Unit)
      (fun z => (u, (⟨a + (z.1 : ℝ) * (b - a), h⟩ : ℂ))) (fun _ => linearRecurrenceDef_96 hI hP hk j (u, a, h))
      (hc.comp ((continuous_const.add (continuous_subtype_val.mul continuous_const)).comp
        continuous_fst)) continuous_const (fun z => hA.2.2 _ (hmem z.1))
      (fun _ => by simpa using linear_recurrence_prop_lem_96 hI hP hk j hla)
    refine ⟨fun x => G (projIcc 0 1 zero_le_one ((x - a) / (b - a)), ()), ?_, ?_, ?_⟩
    · exact (hG.comp ((continuous_projIcc.comp ((continuous_id.sub continuous_const).div_const _)).prodMk
        continuous_const)).continuousOn
    · intro x hx
      have := h_mem_hyp_3442 (projIcc 0 1 zero_le_one ((x - a) / (b - a)), ())
      simpa only [linear_recurrence_eq_lem_574 hx] using this
    · simpa using h_ne_zero_hyp_1506 ()
  choose η hη hr ha using key
  have hb : ∀ j, ∃ j', η j b = linearRecurrenceDef_96 hI hP hk j' (u, b, h) := by
    intro j
    obtain ⟨j', -, hj'⟩ := (linear_recurrence_eq_lem_104 hI hP hk hlb).2.2
      ((mem_rootSet_of_ne (hA.2.2 b ⟨hA.1, le_rfl⟩).ne_zero).2
        (by rw [coe_aeval_eq_eval]; exact hr j b ⟨hA.1, le_rfl⟩))
    exact ⟨j', hj'.symm⟩
  choose τ hτ using hb
  have hinj : Function.Injective τ := by
    intro j j' e
    have h_step_hyp_32032 : MapsTo (fun x => a + b - x) (Icc a b) (Icc a b) := fun x hx =>
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h_step_hyp_41694 : Continuous fun x : ℝ => a + b - x := continuous_const.sub continuous_id
    have := linear_recurrence_eq_of_cont_separable_lem_2 hP hk hA.1 (c := fun x => (u, (⟨a + b - x, h⟩ : ℂ)))
      (g₁ := fun x => η j (a + b - x)) (g₂ := fun x => η j' (a + b - x))
      (hc.comp h_step_hyp_41694).continuousOn ((hη j).comp h_step_hyp_41694.continuousOn h_step_hyp_32032)
      ((hη j').comp h_step_hyp_41694.continuousOn h_step_hyp_32032) (fun x hx => hA.2.2 _ (h_step_hyp_32032 hx))
      (fun x hx => hr j _ (h_step_hyp_32032 hx)) (fun x hx => hr j' _ (h_step_hyp_32032 hx))
      (by show η j (a + b - a) = η j' (a + b - a); rw [add_sub_cancel_left, hτ, hτ, e])
    simp only [add_sub_cancel_right] at this
    exact inj_eq_lem_512 hI hP hk hla ((ha j).symm.trans (this.trans (ha j')))
  exact ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hinj),
    fun j => ⟨η j, hη j, hr j, ha j, hτ j⟩⟩

open scoped Classical in
private def tensorLiouvilleDef_154 (u : Plane k d) (a b h : ℝ) : Perm (Fin k) :=
  if H : ∃ σ, IsContExistsPred14 hI hP hk u a b h σ then H.choose else 1

private theorem linear_recurrence_prop_lem_24 {u : Plane k d} {a b h : ℝ} (hA : ConvexMeasureNs1540 u a b h) :
    IsContExistsPred14 hI hP hk u a b h (tensorLiouvilleDef_154 hI hP hk u a b h) := by
  unfold tensorLiouvilleDef_154
  split_ifs with H
  · exact H.choose_spec
  · exact absurd (linear_recurrence_exists_lem_114 hI hP hk hA) H

private theorem linear_recurrence_eq_of_cont_lem_4 {u : Plane k d} {a b h : ℝ} (hA : ConvexMeasureNs1540 u a b h) {j j' : Fin k}
    {η : ℝ → ℂ} (hη : ContinuousOn η (Icc a b)) (hr : ∀ x ∈ Icc a b, (u.F ⟨x, h⟩).IsRoot (η x))
    (ha : η a = linearRecurrenceDef_96 hI hP hk j (u, a, h)) (hb : η b = linearRecurrenceDef_96 hI hP hk j' (u, b, h)) :
    tensorLiouvilleDef_154 hI hP hk u a b h j = j' := by
  obtain ⟨η', val_fld_128, hr', ha', hb'⟩ := linear_recurrence_prop_lem_24 hI hP hk hA j
  have e := linear_recurrence_eq_of_cont_separable_lem_2 hP hk hA.1 (c := fun x => (u, (⟨x, h⟩ : ℂ)))
    (continuous_const.prodMk (cont_eq_lem_266 continuous_id continuous_const)).continuousOn val_fld_128 hη
    (fun x hx => hA.2.2 x hx) hr' hr (ha'.trans ha.symm)
  exact inj_eq_lem_512 hI hP hk (q := (u, b, h)) (fun t => (hA.2.1 t).2) (hb'.symm.trans (e.trans hb))

private theorem linear_recurrence_eventually_lem_4 (u : Plane k d) :
    ∀ᶠ h in atBot, ∀ a b, ConvexMeasureNs1540 u a b h → tensorLiouvilleDef_154 hI hP hk u a b h = 1 := by
  filter_upwards [eventually_le_atBot (-IsAbsLePred178 hI hk u)] with h hh a b hA
  have hneg : h < 0 := hh.trans_lt (by linarith [cont_le_lem_2 hI hk u])
  have h_norm_le_hyp_172 : ∀ x : ℝ, IsAbsLePred178 hI hk u ≤ ‖(⟨x, h⟩ : ℂ)‖ := fun x => by
    have := abs_im_le_norm (⟨x, h⟩ : ℂ)
    simp only at this
    linarith [neg_le_abs h]
  have h_mem_hyp_1360 : ∀ x : ℝ, (⟨x, h⟩ : ℂ) ∈ slitPlane := fun x => Or.inr hneg.ne
  refine Equiv.ext fun j => ?_
  have deriv_coeff_nat_deg_le_lem_6 : ∀ x : ℝ, IsLinearRecurrenceLtPred8 k j (log ⟨x, h⟩) ^ k = ⟨x, h⟩ := fun x => by
    rw [linear_recurrence_ne_zero_lem hk, exp_log (slitPlane_ne_zero (h_mem_hyp_1360 x))]
  have hLc : Continuous fun x : ℝ => IsLinearRecurrenceLtPred8 k j (log ⟨x, h⟩) :=
    (cont_lt_lem_6 _).comp (continuous_iff_continuousAt.2 fun x =>
      ContinuousAt.comp (g := Complex.log) (continuousAt_clog (h_mem_hyp_1360 x)) (cont_eq_lem_266 continuous_id continuous_const).continuousAt)
  rw [Perm.one_apply]
  exact linear_recurrence_eq_of_cont_lem_4 hI hP hk hA (η := fun x => contDef_22 hI hk (u, IsLinearRecurrenceLtPred8 k j (log ⟨x, h⟩)))
    (cont_eq_of_norm_lem hI hk continuousOn_const hLc.continuousOn (fun x _ => deriv_coeff_nat_deg_le_lem_6 x)
      (fun x _ => h_norm_le_hyp_172 x))
    (fun x _ => (separable_prop_of_norm_lem_2 hI hk (deriv_coeff_nat_deg_le_lem_6 x) (h_norm_le_hyp_172 x)).2)
    (linear_recurrence_eq_lem_528 hI hP hk j (fun t => (hA.2.1 t).1) hh).symm
    (linear_recurrence_eq_lem_528 hI hP hk j (fun t => (hA.2.1 t).2) hh).symm

private theorem linear_recurrence_eventually_lem_16 (u : Plane k d) : ∀ᶠ a in atTop, ConvexMeasureNs1540 u (-a) a a ∧
    ∀ j j', (tensorLiouvilleDef_154 hI hP hk u (-a) a a).SameCycle j j' := by
  filter_upwards [eventually_ge_atTop (IsAbsLePred178 hI hk u)] with a ha
  have hpos : 0 < a := zero_lt_one.trans_le ((cont_le_lem_2 hI hk u).trans ha)
  have core_arithmetic_eq_of_has_deriv_lem_2 : ∀ x t : ℝ, |x| = a → IsAbsLePred178 hI hk u ≤ ‖(⟨x, t⟩ : ℂ)‖ := fun x t hx => by
    have := abs_re_le_norm (⟨x, t⟩ : ℂ)
    simp only at this
    linarith
  have core_arithmetic_eq_of_has_deriv_lem : ∀ x : ℝ, IsAbsLePred178 hI hk u ≤ ‖(⟨x, a⟩ : ℂ)‖ := fun x => by
    have := abs_im_le_norm (⟨x, a⟩ : ℂ)
    simp only at this
    rw [abs_of_pos hpos] at this
    linarith
  have hA : ConvexMeasureNs1540 u (-a) a a := ⟨by linarith, fun t =>
    ⟨separable_prop_of_norm_lem hI hk (core_arithmetic_eq_of_has_deriv_lem_2 _ t (by simp [abs_of_pos hpos])),
      separable_prop_of_norm_lem hI hk (core_arithmetic_eq_of_has_deriv_lem_2 _ t (abs_of_pos hpos))⟩,
    fun x _ => separable_prop_of_norm_lem hI hk (core_arithmetic_eq_of_has_deriv_lem x)⟩
  refine ⟨hA, ?_⟩
  set σ := tensorLiouvilleDef_154 hI hP hk u (-a) a a with hσ
  have h_mem_hyp_1360 : ∀ x : ℝ, (⟨x, a⟩ : ℂ) ∈ slitPlane := fun x => Or.inr hpos.ne'
  have deriv_coeff_nat_deg_le_lem_6 : ∀ (m : ℤ) (x : ℝ), IsLinearRecurrenceLtPred8 k m (log ⟨x, a⟩) ^ k = ⟨x, a⟩ := fun m x => by
    rw [linear_recurrence_ne_zero_lem hk, exp_log (slitPlane_ne_zero (h_mem_hyp_1360 x))]
  have core_arithmetic_exists_lem_630 : ∀ j : Fin k, ((σ j : ℕ) : ℤ) ≡ (j : ℤ) - 1 [ZMOD k] := by
    intro j
    have hLc : Continuous fun x : ℝ => IsLinearRecurrenceLtPred8 k ((j : ℤ) - 1) (log ⟨x, a⟩) :=
      (cont_lt_lem_6 _).comp (continuous_iff_continuousAt.2 fun x =>
        ContinuousAt.comp (g := Complex.log) (continuousAt_clog (h_mem_hyp_1360 x)) (cont_eq_lem_266 continuous_id continuous_const).continuousAt)
    obtain ⟨η', val_fld_128, hr', ha', hb'⟩ := linear_recurrence_prop_lem_24 hI hP hk hA j
    have e := linear_recurrence_eq_of_cont_separable_lem_2 hP hk hA.1 (c := fun x => (u, (⟨x, a⟩ : ℂ)))
      (g₂ := fun x => contDef_22 hI hk (u, IsLinearRecurrenceLtPred8 k ((j : ℤ) - 1) (log ⟨x, a⟩)))
      (continuous_const.prodMk (cont_eq_lem_266 continuous_id continuous_const)).continuousOn val_fld_128
      (cont_eq_of_norm_lem hI hk continuousOn_const hLc.continuousOn (fun x _ => deriv_coeff_nat_deg_le_lem_6 _ x)
        (fun x _ => core_arithmetic_eq_of_has_deriv_lem x))
      (fun x hx => hA.2.2 x hx) hr' (fun x _ => (separable_prop_of_norm_lem_2 hI hk (deriv_coeff_nat_deg_le_lem_6 _ x) (core_arithmetic_eq_of_has_deriv_lem x)).2)
      (ha'.trans (linear_recurrence_eq_lem_554 hI hP hk j ha hpos))
    rw [hb', linear_recurrence_eq_lem_446 hI hP hk _ ha] at e
    exact linear_recurrence_prop_lem_190 hk (linear_recurrence_eq_of_norm_lem hI hk (deriv_coeff_nat_deg_le_lem_6 _ a) (deriv_coeff_nat_deg_le_lem_6 _ a) (core_arithmetic_eq_of_has_deriv_lem a) e)
  have h_step_hyp_28920 : ∀ (n : ℕ) (j : Fin k), (((σ ^ n) j : ℕ) : ℤ) ≡ (j : ℤ) - n [ZMOD k] := by
    intro n
    induction n with
    | zero => intro j; simp [Int.ModEq.refl]
    | succ n ih =>
      intro j
      rw [pow_succ', Perm.mul_apply]
      have := (core_arithmetic_exists_lem_630 ((σ ^ n) j)).trans ((ih j).sub_right 1)
      push_cast
      convert this using 1
      ring
  intro j j'
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = ((j : ℤ) - j') % k :=
    ⟨_, Int.toNat_of_nonneg (Int.emod_nonneg _ hk'.ne')⟩
  refine ⟨n, ?_⟩
  rw [zpow_natCast]
  apply Fin.ext
  have h1 := h_step_hyp_28920 n j
  rw [hn] at h1
  have h2 : (j : ℤ) - ((j : ℤ) - j') % k ≡ j' [ZMOD k] := by
    have h3 : (j : ℤ) - ((j : ℤ) - j') % k ≡ (j : ℤ) - ((j : ℤ) - j') [ZMOD k] :=
      Int.ModEq.sub_left _ (Int.mod_modEq _ _)
    simpa using h3
  have h4 := h1.trans h2
  have e1 := Int.emod_eq_of_lt (a := (((σ ^ n) j : ℕ) : ℤ)) (b := (k : ℤ))
    (by positivity) (by exact_mod_cast ((σ ^ n) j).2)
  have e2 := Int.emod_eq_of_lt (a := ((j' : ℕ) : ℤ)) (b := (k : ℤ)) (by positivity)
    (by exact_mod_cast j'.2)
  unfold Int.ModEq at h4
  omega

private def matrixDef_10 : Frame k d where
  Y := linearRecurrenceDef_96 hI hP hk
  M := tensorLiouvilleDef_154 hI hP hk
  line _ _ _ hl := ⟨linear_recurrence_eq_lem_104 hI hP hk hl, fun j => cont_prop_lem_76 hI hP hk j hl,
    linear_recurrence_eventually_lem_18 hP hk hl⟩
  cross _ _ _ _ j hA := linear_recurrence_prop_lem_24 hI hP hk hA j
  low := linear_recurrence_eventually_lem_4 hI hP hk
  top := linear_recurrence_eventually_lem_16 hI hP hk

end Frame

theorem linear_recurrence_eq_lem_1004 : IsCoreArithmeticEqPred1426 := fun hI hP _ _ hk => ⟨matrixDef_10 hI hP hk⟩

end Arithmetic2.MilnorWood.LinearRecurrenceNs140
