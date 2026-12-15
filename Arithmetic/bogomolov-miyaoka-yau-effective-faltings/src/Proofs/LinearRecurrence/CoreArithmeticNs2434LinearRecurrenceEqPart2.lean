import Proofs.LinearRecurrence.CoreArithmeticNs2434LinearRecurrenceEq
import Proofs.LinearRecurrence.LinearRecurrenceNs130SeparableEq24

noncomputable section

open Set Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs2434
open Genus (CoreArithmeticNs2430 CoreArithmeticEchelonNs2)
open LinearRecurrenceNs130 (coeff_tot_deg_le_of_abs_lem CoreArithmeticEchelonNs MatrixLinearNs1476 matrix_linear_nonempty_lem_12 shift deg_nat_deg_eq_lem_16 coeff_nat_deg_lt_lem)

private lemma linear_recurrence_eq_lem_738 {R : Type} [CommRing R] (S : Subalgebra R R⸨X⸩) (r : R) (y : S) :
    ((r • y : S) : R⸨X⸩) = r • (y : R⸨X⸩) := by
  ext n
  simp [Algebra.smul_def, HahnSeries.algebraMap_apply']

private lemma sum_eq_lem_1600 (pl : CoreArithmeticStruct500) {R : Type} [CommRing R] {g m : ℕ} {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs)
    {p : ℕ → R} (hp : IsWittSubspacePropPred52 C p) (a : Fin m → R) : value_2 p (shift C m a) = p m + ∑ j, a j * p j := by
  obtain ⟨⟨χ, hχ⟩, hf, -⟩ := (pl R g C hC).2 p hp
  have hmem : ∀ j, C.f j ∈ C.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  have hs : shift C m a = ((⟨C.f m, hmem m⟩ + ∑ j, a j • ⟨C.f j, hmem j⟩ : C.ring) : R⸨X⸩) := by
    simp only [shift, Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, linear_recurrence_eq_lem_738]
  rw [hs, ← hχ, map_add, map_sum]
  simp only [map_smul]
  simp only [hχ, hf, smul_eq_mul]

private lemma inj_prod_iff_lem_2 {n : ℕ} (x : Fin n → ℂ) : Function.Injective x ↔
    ∏ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 ≠ q.2), (x q.1 - x q.2) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_ne_zero, Prod.forall]
  exact ⟨fun h a b hab => h.ne hab, fun h a b hab => by_contra fun coeff_ne_zero_of_val_lem => h a b coeff_ne_zero_of_val_lem hab⟩

private lemma inj_eq_lem_264 (e : IsMvpolyPolyDegLtPred4) (sp : SchemesCurvesNs322) {g n k : ℕ} {M : SchemesCurvesNs12 ℂ g n} (hM : M.CoreArithmeticModelNs)
    (hinj : Function.Injective M.val) (hg : 2 * g + 2 ≤ k) : ∃ a' : Fin (k + 1) → ℤ,
      Function.Injective fun i => value_2 (M.val i) (shift M.toCoreArithmeticNs2430 (k + 1) fun j => (a' j : ℂ)) := by
  let L : Fin n → Fin n → MvPolynomial (Fin (k + 1)) ℂ := fun i j =>
    MvPolynomial.C (M.val i (k + 1) - M.val j (k + 1)) +
      ∑ l : Fin (k + 1), MvPolynomial.C (M.val i l - M.val j l) * MvPolynomial.X l
  have hL : ∀ x i j, MvPolynomial.eval x (L i j) =
      (M.val i (k + 1) - M.val j (k + 1)) + ∑ l : Fin (k + 1), (M.val i l - M.val j l) * x l := by
    intro x i j
    simp [L]
  have zmodDef_48 : ∀ (x : Fin (k + 1) → ℂ) i,
      value_2 (M.val i) (shift M.toCoreArithmeticNs2430 (k + 1) x) = M.val i (k + 1) + ∑ l, x l * M.val i l :=
    fun x i => sum_eq_lem_1600 e.points hM.1 (hM.2 i) x
  have coeff_ne_zero_of_val_lem : ∏ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 ≠ q.2), L q.1 q.2 ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    rintro ⟨i, j⟩ hq witt_subspace_eq_zero_lem_174
    have hij : i ≠ j := (Finset.mem_filter.1 hq).2
    have h0 : M.val i (k + 1) - M.val j (k + 1) = 0 := by
      have := hL 0 i j
      simp only [witt_subspace_eq_zero_lem_174, map_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at this
      exact this.symm
    have hl : ∀ l : Fin (k + 1), M.val i l = M.val j l := by
      intro l
      have := hL (Pi.single l 1) i j
      simp only [witt_subspace_eq_zero_lem_174, map_zero, h0, zero_add, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
      exact (sub_eq_zero.1 this.symm)
    have hp := (e.points ℂ g M.toCoreArithmeticNs2430 hM.1).2
    obtain ⟨χ, hχ⟩ := (hp _ (hM.2 i)).1
    obtain ⟨χ', hχ'⟩ := (hp _ (hM.2 j)).1
    have hf := (hp _ (hM.2 i)).2.1
    have hf' := (hp _ (hM.2 j)).2.1
    have h_step_hyp_57216 : χ = χ' := (sp g k M.toCoreArithmeticNs2430 hM.1 hg).1 χ χ' fun l y hy => by
      rw [hχ, hχ', hy, hf, hf']
      exact hl ⟨l, by omega⟩
    refine hij (hinj (funext fun l => ?_))
    have hmem : M.f l ∈ M.ring := Algebra.subset_adjoin ⟨l, rfl⟩
    rw [← hf, ← hf']
    exact (hχ ⟨_, hmem⟩).symm.trans ((congrArg (fun χ₀ => χ₀ ⟨_, hmem⟩) h_step_hyp_57216).trans (hχ' ⟨_, hmem⟩))
  obtain ⟨a', ha'⟩ := LinearRecurrenceNs130.mvpoly_poly_ne_zero_lem_238 coeff_ne_zero_of_val_lem
  refine ⟨a', (inj_prod_iff_lem_2 _).2 ?_⟩
  rw [MvPolynomial.eval_prod] at ha'
  convert ha' using 2 with q
  rw [hL, zmodDef_48, zmodDef_48, add_sub_add_comm, ← Finset.sum_sub_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun l _ => by ring)

theorem linear_recurrence_lt_lem_16 : IsArtinGaloisEqPred60 := by
  intro e scheme_eq_lem_284 polynomial_rings_prop_lem_664 sp tac_step_4 g n k d R _ _ _ _ M hM hS hinj hg hd
  have hk : 0 < k := by omega
  have hg' : 2 * g ≤ k := by omega
  have matrix_linear_exists_lem_288 : ∀ i (ρ : R →+* ℂ), IsWittSubspacePropPred52 (M.toCoreArithmeticNs2430.map ρ) (ρ ∘ M.val i) ∧
      ∀ y, value_2 (ρ ∘ M.val i) (y.map ρ) = ρ (value_2 (M.val i) y) :=
    fun i ρ => ((e.points R g M.toCoreArithmeticNs2430 hM.1).2 _ (hM.2 i)).2.2.2.2.1 ℂ ρ
  have hV : ∀ ρ : R →+* ℂ, (M.map ρ).CoreArithmeticModelNs :=
    fun ρ => ⟨((e.val_fld_2524 g R M.toCoreArithmeticNs2430 hM.1).2.2.2.2 ℂ ρ).1, fun i => (matrix_linear_exists_lem_288 i ρ).1⟩
  have h_coeff_eq_hyp_48 : ∀ (ρ : R →+* ℂ) (m : ℕ) (b : Fin m → ℤ),
      shift (M.map ρ).toCoreArithmeticNs2430 m (fun j => (b j : ℂ)) = (shift M.toCoreArithmeticNs2430 m fun j => (b j : R)).map ρ := by
    intro ρ m b
    show shift (M.toCoreArithmeticNs2430.map ρ) m _ = _
    rw [← LinearRecurrenceNs130.linear_recurrence_eq_lem_956]
    simp only [map_intCast]
  have h_step_hyp_864 : ∀ (ρ : R →+* ℂ) (m : ℕ) (b : Fin m → ℤ) i,
      value_2 ((M.map ρ).val i) (shift (M.map ρ).toCoreArithmeticNs2430 m (fun j => (b j : ℂ))) =
        ρ (value_2 (M.val i) (shift M.toCoreArithmeticNs2430 m fun j => (b j : R))) := by
    intro ρ m b i
    rw [h_coeff_eq_hyp_48]
    exact (matrix_linear_exists_lem_288 i ρ).2 _
  obtain ⟨ι, hι⟩ := LinearRecurrenceNs130.inj_prop_lem_164 R
  have h_inj_hyp_20 : Function.Injective (M.map ι).val := fun i j h => hinj (funext fun l => hι (congrFun h l))
  obtain ⟨a', ha'⟩ := inj_eq_lem_264 (k := k) e sp (hV ι) h_inj_hyp_20 (by omega)
  obtain ⟨Q, h_ne_zero_hyp_604, hQ⟩ := tac_step_4 g n k d (M.map ι) (fun j => (a' j : ℂ)) (hV ι) hg hd
  obtain ⟨a, ha⟩ := LinearRecurrenceNs130.mvpoly_poly_ne_zero_lem_238 h_ne_zero_hyp_604
  have h_step_hyp_7706 : ∀ ρ : R →+* ℂ, ∃ w : LinearRecurrenceNs90 k d n,
      IsLinearRecurrenceEqPred242 (M.map ρ) (fun j => (a j : ℂ)) (fun j => (a' j : ℂ)) w ∧
      (∀ v, IsLinearRecurrenceEqPred242 (M.map ρ) (fun j => (a j : ℂ)) (fun j => (a' j : ℂ)) v → v = w) ∧
      ∀ i, (w.1.F (w.2 i).1).IsRoot (w.2 i).2 := by
    intro ρ
    obtain ⟨w, h_step_hyp_20176, h_step_hyp_53256, hw₁, hw₂, hw₃, hw⟩ := polynomial_rings_prop_lem_664 g n k d Unit ⊤ (M.map ρ).card_le_of_prime_lem_16 (fun _ => M.map ρ) (fun _ j => (a j : ℂ))
      (fun _ j => (a' j : ℂ)) hk hg' hd (fun _ => ⟨hV ρ, rfl⟩) (fun _ => Algebra.mem_top)
      (fun _ => Algebra.mem_top) (fun _ => Algebra.mem_top)
    exact ⟨w (), ((hw ()).1 _).2 rfl, fun v core_arithmetic_eq_lem_15176 => ((hw ()).1 v).1 core_arithmetic_eq_lem_15176, fun i => ((hw ()).2.2 i).1⟩
  obtain ⟨c, hc, H⟩ := e.val_fld_3776 g k d hk hd
  obtain ⟨φ, hφ, h_measurable_hyp_72⟩ := e.val_fld_2524.log_sum_ne_zero_lem hM.1 hg' fun j => (a j : R)
  obtain ⟨f, hf, hfm⟩ := e.val_fld_2524.log_sum_ne_zero_lem hM.1 (hg'.trans k.le_succ) fun j => (a' j : R)
  obtain ⟨polynomialRingsDef_244, D, hD⟩ := H R M.toCoreArithmeticNs2430 φ.1 f.1 hM.1 φ.2 f.2 h_measurable_hyp_72 hfm
  obtain ⟨hsep, h_step_hyp_16120⟩ := LinearRecurrenceNs130.separable_nat_deg_iff_lem D d
  obtain ⟨Θ, hΘ⟩ := scheme_eq_lem_284 k hk
  obtain ⟨T, hT⟩ : ∃ T : Fin n → R, T = fun i => value_2 (M.val i) (shift M.toCoreArithmeticNs2430 k fun j => (a j : R)) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Fin n → R, Y = fun i => value_2 (M.val i) (shift M.toCoreArithmeticNs2430 (k + 1) fun j => (a' j : R)) :=
    ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : R, h = hsep * (∏ i, MvPolynomial.aeval (fun o : Option (CoreArithmeticNs30 k) => o.elim (T i) polynomialRingsDef_244) Θ) *
      (∏ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 ≠ q.2), (T q.1 - T q.2)) *
      ∏ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 ≠ q.2), (Y q.1 - Y q.2) := ⟨_, rfl⟩
  have key : ∀ (ρ : R →+* ℂ) (u : LinearRecurrenceNs90 k d n), IsLinearRecurrenceEqPred242 (M.map ρ) (fun j => (a j : ℂ)) (fun j => (a' j : ℂ)) u →
      (ρ h ≠ 0 ↔ (coeff_le_lem_2 u.1.2).Separable ∧ (∀ i, (u.1.F (u.2 i).1).Separable) ∧
        Function.Injective (fun i => (u.2 i).1) ∧ Function.Injective (fun i => (u.2 i).2)) := by
    intro ρ u hu
    have hfst : (fun i => (u.2 i).1) = fun i => ρ (T i) := funext fun i => by
      rw [hu.2 i, hT]
      exact h_step_hyp_864 ρ k a i
    have hsnd : (fun i => (u.2 i).2) = fun i => ρ (Y i) := funext fun i => by
      rw [hu.2 i, hY]
      exact h_step_hyp_864 ρ (k + 1) a' i
    obtain ⟨φ', hφ', h_step_hyp_10656⟩ := e.val_fld_2524.log_sum_ne_zero_lem (hV ρ).1 hg' fun j => (a j : ℂ)
    obtain ⟨f', hf', h_poly_eq_hyp_6⟩ := e.val_fld_2524.log_sum_ne_zero_lem (hV ρ).1 (hg'.trans k.le_succ) fun j => (a' j : ℂ)
    have matrix_linear_eq_lem_8968 := hu.1 φ' f' hφ' hf'
    obtain ⟨v, core_arithmetic_eq_lem_15176, h_eq_hyp_7886, h_ideal_eq_hyp_44⟩ := hD ρ φ' f' (by rw [hφ', h_coeff_eq_hyp_48, hφ]) (by rw [hf', h_coeff_eq_hyp_48, hf])
    have hA := e.val_fld_2382.1 g _ (hV ρ).1
    have h1 : u.1.1 = ρ ∘ polynomialRingsDef_244 :=
      ((e.val_fld_3280 _ g k φ' f' hA hk h_step_hyp_10656 h_poly_eq_hyp_6).2.1.unique matrix_linear_eq_lem_8968.2.2.1 core_arithmetic_eq_lem_15176.2.2.1).trans h_eq_hyp_7886
    have h2 : coeff_le_lem_2 u.1.2 = coeff_le_lem_2 v.2 := (e.val_fld_4598 _ g k φ' f' hA hk h_step_hyp_10656 h_poly_eq_hyp_6).1.unique
      ⟨deg_nat_deg_eq_lem_16 _, matrix_linear_eq_lem_8968.2.2.2⟩ ⟨deg_nat_deg_eq_lem_16 _, core_arithmetic_eq_lem_15176.2.2.2⟩
    have hs : (coeff_le_lem_2 u.1.2).Separable ↔ ρ hsep ≠ 0 := by
      rw [h2]
      exact h_step_hyp_16120 ρ c _ (Int.cast_ne_zero.2 hc) (deg_nat_deg_eq_lem_16 _) (coeff_nat_deg_lt_lem _) h_ideal_eq_hyp_44
    have hθ : (∀ i, (u.1.F (u.2 i).1).Separable) ↔
        ∏ i, ρ (MvPolynomial.aeval (fun o : Option (CoreArithmeticNs30 k) => o.elim (T i) polynomialRingsDef_244) Θ) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      refine forall_congr' fun i => ?_
      have h_step_hyp_932 : ρ (MvPolynomial.aeval (fun o : Option (CoreArithmeticNs30 k) => o.elim (T i) polynomialRingsDef_244) Θ) =
          MvPolynomial.aeval (fun o : Option (CoreArithmeticNs30 k) => o.elim (ρ (T i)) (ρ ∘ polynomialRingsDef_244)) Θ := by
        refine (MvPolynomial.comp_aeval_apply _ ρ.toIntAlgHom Θ).trans (congrArg (MvPolynomial.aeval · Θ) ?_)
        funext o
        cases o <;> rfl
      rw [← hΘ d u.1 (u.2 i).1, congrFun hfst i, h1, h_step_hyp_932]
      simp
    rw [hfst, hsnd, inj_prod_iff_lem_2, inj_prod_iff_lem_2, hs, hθ, hh]
    simp only [map_mul, map_prod, map_sub, mul_ne_zero_iff, and_assoc]
  have h_lt_hyp_2068 : ι h ≠ 0 := by
    obtain ⟨w, hw, -, -⟩ := h_step_hyp_7706 ι
    have h_step_hyp_58940 := (hQ (fun j => (a j : ℂ)) w ha hw).2.2 ⟨hS ℂ ι hι, h_inj_hyp_20⟩
    have hY' : (fun i => (w.2 i).2) = fun i =>
        value_2 ((M.map ι).val i) (shift (M.map ι).toCoreArithmeticNs2430 (k + 1) fun j => (a' j : ℂ)) :=
      funext fun i => by rw [hw.2 i]
    exact (key ι w hw).2 ⟨h_step_hyp_58940.1.2, fun i => (h_step_hyp_58940.2.1 i).2.1, h_step_hyp_58940.2.2, hY' ▸ ha'⟩
  refine ⟨a, a', h, fun h0 => h_lt_hyp_2068 (by rw [h0, map_zero]), fun ρ u hρ hu => ?_⟩
  obtain ⟨hs, hF, h1, h2⟩ := (key ρ u hu).1 hρ
  obtain ⟨w, -, hwu, witt_subspace_prop_of_mvpoly_poly_lem_138⟩ := h_step_hyp_7706 ρ
  obtain rfl := hwu u hu
  obtain ⟨φ', hφ', h_step_hyp_10656⟩ := e.val_fld_2524.log_sum_ne_zero_lem (hV ρ).1 hg' fun j => (a j : ℂ)
  obtain ⟨f', hf', -⟩ := e.val_fld_2524.log_sum_ne_zero_lem (hV ρ).1 (hg'.trans k.le_succ) fun j => (a' j : ℂ)
  have matrix_linear_eq_lem_8968 := hu.1 φ' f' hφ' hf'
  have hA := e.val_fld_2382.1 g _ (hV ρ).1
  exact ⟨⟨(e.val_fld_1196 _ g k d φ' f' u.1 hA hk matrix_linear_eq_lem_8968).2.1 hs, fun i => ⟨mem_univ _, hF i, witt_subspace_prop_of_mvpoly_poly_lem_138 i⟩, h1⟩, h2⟩

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs2434
