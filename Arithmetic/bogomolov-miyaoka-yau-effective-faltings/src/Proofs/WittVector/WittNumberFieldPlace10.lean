import Proofs.NumberField.NumberFieldPlaceMvpoly67
import Proofs.MvPolynomial.MvpolyCoeffFinsuppLe
import Proofs.NumberField.NumberFieldFinrankLogLe16
import Proofs.NumberField.NumberFieldPlaceFinrankLe12
import Proofs.NumberField.NumberFieldFinrankLogLe7
import Proofs.NumberField.NumberFieldFinrankRingHomLt
import Proofs.WittVector.WittMvpolyAlgHom5

open scoped BigOperators
open Classical
noncomputable section
namespace aux_sym_5167.Flat.One
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 Module IsDedekindDomain
open aux_sym_5167.AuxNs477 aux_sym_5167.AuxNs477.AuxNs306
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

namespace AuxNs2294
variable {F : Type} [Field F] [NumberField F]

def aux_sym_5188 (r o δ : ℕ) : Prop := 0 < o ∧ ((r ^ 2 ≤ o ∧ r * δ ≤ o) ∨ (o < r ^ 2 ∧ δ ≤ 1))

def auxDef_2208 (r o : ℕ) : ℕ := if o < r ^ 2 then o else r

def auxDef_2285 (r o : ℕ) : ℕ := if o < r ^ 2 then 1 else o / r

def auxDef_4663 (r : ℕ) (hr : 1 ≤ r) (j : Fin 3) (o : ℕ) : aux_sym_371 r :=
  (j, some ⟨min (auxDef_2208 r o - 1) (r ^ 2 - 1), by have : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ hr; omega⟩)

theorem aux_eq_lem_8735 (r : ℕ) (hr : 2 ≤ r) (j : Fin 3) {o : ℕ} (ho : 0 < o) : (auxDef_4663 r (by omega) j o).e = auxDef_2208 r o := by
  have h1 : r ≤ r ^ 2 := by nlinarith
  simp only [auxDef_4663, aux_sym_371.e, Option.elim, auxDef_2208]
  split_ifs with h <;> omega

theorem aux_le_lem_6420 {r o δ : ℕ} (hr : 2 ≤ r) (h : aux_sym_5188 r o δ) :
    0 < auxDef_2285 r o ∧ δ ≤ auxDef_2285 r o ∧ auxDef_2208 r o * auxDef_2285 r o ≤ o := by
  have h1 : r ≤ r ^ 2 := by nlinarith
  obtain ⟨h0, h⟩ := h
  simp only [auxDef_2285, auxDef_2208]
  split_ifs with ho
  · refine ⟨one_pos, ?_, by omega⟩
    rcases h with h | h
    · omega
    · exact h.2
  · rcases h with h | h
    · refine ⟨Nat.div_pos (by omega) (by omega), (Nat.le_div_iff_mul_le (by omega)).2 (by linarith [h.2]),
        Nat.mul_div_le o r⟩
    · omega

theorem aux_le_lem_201 {x : F} {t : ℕ} (hsize : (aux_sym_177 t : ℝ) * numberFieldFinrankLogDef_47 (order t) F ≤ aux_sym_4157.ht x)
    (h_step_31637 : 40 ≤ numberFieldFinrankLogDef_47 (order t) F) : 8 * numberFieldFinrankLogDef_47 (order t) F ≤ aux_sym_4157.ht x := by
  have : (8 : ℝ) ≤ aux_sym_177 t := by
    have : 8 ≤ aux_sym_177 t := by
      simp only [aux_sym_177, aux_sym_5647, auxDef_4097]; nlinarith [Nat.zero_le (order t)]
    exact_mod_cast this
  nlinarith

theorem aux_le_lem_8204 {x : F} {t : ℕ} (hsize : (aux_sym_177 t : ℝ) * numberFieldFinrankLogDef_47 (order t) F ≤ aux_sym_4157.ht x)
    (h_step_31637 : 40 ≤ numberFieldFinrankLogDef_47 (order t) F) : 4 * (aux_sym_5647 t : ℝ) ≤ aux_sym_4157.ht x + numberFieldFinrankLogDef_47 (order t) F := by
  have : (aux_sym_5647 t : ℝ) ≤ aux_sym_177 t := by
    have : aux_sym_5647 t ≤ aux_sym_177 t := by
      have hm1 : 1 ≤ aux_sym_5647 t := by unfold aux_sym_5647 auxDef_4097; omega
      have h2 : 1 ≤ aux_sym_5647 t ^ 2 + order t := by nlinarith
      simp only [aux_sym_177]
      calc aux_sym_5647 t = aux_sym_5647 t * 1 := (mul_one _).symm
        _ ≤ aux_sym_5647 t * (aux_sym_5647 t ^ 2 + order t) := Nat.mul_le_mul_left _ h2
    exact_mod_cast this
  have hm : (0 : ℝ) ≤ aux_sym_5647 t := Nat.cast_nonneg _
  nlinarith

theorem of_mvpoly_lem_462 {ι : Type} (p : ℕ) [Fact p.Prime] (m : ℕ)
    (h_step_32633 : ∀ k : Fin 2, auxDef_2553 2 (m + 1) k = (fun _ : Fin 2 ⊕ ι => m + 1) (Sum.inl k)) (h : MvPolynomial (Fin 2) (aux_sym_7932 p)) :
    rename (aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2270.aux_decl_674 Sum.inl h_step_32633) (aux_sym_2528 p (auxDef_2553 2 (m + 1)) (aux_sym_7932 p) h) =
      aux_sym_2528 p (fun _ : Fin 2 ⊕ ι => m + 1) (aux_sym_7932 p) (rename Sum.inl h) := by
  have key : (rename (aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2270.aux_decl_674 Sum.inl h_step_32633)).comp (aux_sym_2528 p (auxDef_2553 2 (m + 1)) (aux_sym_7932 p)) =
      (aux_sym_2528 p (fun _ : Fin 2 ⊕ ι => m + 1) (aux_sym_7932 p)).comp (rename Sum.inl) := by
    refine MvPolynomial.algHom_ext fun y => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, aux_sym_2528, aux_sym_2528, aeval_X, aeval_X, map_pow,
      ← aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2270.witt_alg_hom_lem (p := p) (K := aux_sym_7932 p) (dep := fun _ : Fin 2 ⊕ ι => m + 1)
        (h_step_5712 := auxDef_2553 2 (m + 1)) (φ := Sum.inl) h_step_32633 y, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key h

theorem aux_lem_26450 (x : 𝓞 F) (n : ℕ) : aux_sym_2211 (x ^ n) ≤ n * aux_sym_2211 x := by
  induction n with
  | zero => simp [aux_sym_2211, house_eq_sup']
  | succ n ih =>
    rw [pow_succ]; push_cast
    linarith [(AuxNs781.aux_sym_8249 F (x ^ n) x).1]

theorem aux_lem_136 (v : HeightOneSpectrum (𝓞 F)) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_61 v (x * y) = aux_sym_61 v x + aux_sym_61 v y := by
  unfold aux_sym_61
  rw [← Ideal.span_singleton_mul_span_singleton]
  refine multiplicity_mul (Ideal.prime_of_isPrime v.ne_bot v.isPrime) ?_
  refine FiniteMultiplicity.of_not_isUnit ?_ ?_
  · rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top
  · rw [Ideal.span_singleton_mul_span_singleton, Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact mul_ne_zero hx hy

theorem aux_lem_603 (v : HeightOneSpectrum (𝓞 F)) : aux_sym_61 v (1 : 𝓞 F) = 0 := by
  unfold aux_sym_61; rw [Ideal.span_singleton_one]
  have h_step_13830 : ¬IsUnit v.asIdeal := by rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top
  exact (multiplicity_eq_zero (FiniteMultiplicity.of_not_isUnit h_step_13830 (by rw [Ideal.zero_eq_bot]; exact top_ne_bot))).2
    fun h => v.isPrime.ne_top (top_le_iff.1 (Ideal.le_of_dvd h))

theorem aux_lem_108 (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} (hx : x ≠ 0) (n : ℕ) : aux_sym_61 v (x ^ n) = n * aux_sym_61 v x := by
  induction n with
  | zero => simp [aux_lem_603]
  | succ n ih => rw [pow_succ, aux_lem_136 v (pow_ne_zero _ hx) hx, ih]; ring

theorem aux_mem_lem_897 (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} {n : ℕ} (h : n ≤ aux_sym_61 v x) : x ∈ v.asIdeal ^ n := by
  rw [← Ideal.dvd_span_singleton]; exact pow_dvd_of_le_multiplicity h

theorem lt_of_place_lem_8 {x : 𝓞 F} (hx : x ≠ 0) (v : InfinitePlace F) : 0 < v (x : F) :=
  InfinitePlace.pos_iff.2 (by exact_mod_cast hx)

theorem log_le_of_place_lem_18 {x : 𝓞 F} (hx : x ≠ 0) (v : InfinitePlace F) : Real.log (v (x : F)) ≤ aux_sym_2211 x :=
  (Real.log_le_iff_le_exp (lt_of_place_lem_8 hx v)).2 (aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29.AuxNs2699.exp_le_of_place_lem_5 v x)

theorem aux_sym_505 (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ aux_sym_127 v := by
  have aux_sym_6589 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 aux_sym_6589)

theorem aux_le_lem_6995 : 2 ≤ finrankExpDef F := by
  unfold finrankExpDef
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have he : 1 ≤ Real.exp (numberFieldFinrankLogDef_102 F) := Real.one_le_exp (aux_le_lem_9731 F)
  have aux_sym_5488 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  nlinarith

theorem exp_le_lem {aux_sym_5721 aux_sym_8261 lv θ R G aux_sym_2857 : ℝ} (aux_sym_10818 : 0 < aux_sym_5721) (aux_sym_2030 : 0 < aux_sym_8261) (hR : 0 < R) (hG : 0 ≤ G) (h_step_2826 : 0 ≤ aux_sym_2857)
    (h1 : R * Real.log aux_sym_5721 ≤ (R - 1) * θ + Real.log lv) (h2 : (R + 1) * θ - 2 * R ≤ Real.log aux_sym_8261) (n k : ℕ)
    (hn : (n : ℝ) = G) (hk : (k : ℝ) = aux_sym_2857) :
    aux_sym_5721 ^ n * Real.exp (G * (θ - Real.log lv) / R - 2 * R * aux_sym_2857 + aux_sym_2857 * (R + 1) * θ) ≤ aux_sym_8261 ^ k * Real.exp (G * θ) := by
  have aux_sym_6793 : G * Real.log aux_sym_5721 ≤ G * (((R - 1) * θ + Real.log lv) / R) :=
    mul_le_mul_of_nonneg_left ((le_div_iff₀ hR).2 (by linarith)) hG
  have aux_sym_4295 : G * (((R - 1) * θ + Real.log lv) / R) + G * (θ - Real.log lv) / R = G * θ := by
    field_simp; ring
  have h_step_3251 : aux_sym_2857 * ((R + 1) * θ - 2 * R) ≤ aux_sym_2857 * Real.log aux_sym_8261 := mul_le_mul_of_nonneg_left h2 h_step_2826
  have e1 : aux_sym_5721 ^ n = Real.exp (n * Real.log aux_sym_5721) := by rw [Real.exp_nat_mul, Real.exp_log aux_sym_10818]
  have e2 : aux_sym_8261 ^ k = Real.exp (k * Real.log aux_sym_8261) := by rw [Real.exp_nat_mul, Real.exp_log aux_sym_2030]
  rw [e1, e2, ← Real.exp_add, ← Real.exp_add, hn, hk]
  exact Real.exp_le_exp.2 (by linarith)

theorem aux_sym_5596 {t : ℕ} (hCE : AuxNs1535) (h_step_18872 : auxDef_4770 3 (auxDef_10092 3) (auxDef_9730 3) (auxDef_9187 3))
    (c : aux_sym_280 F (order t) (aux_sym_327 t) (AuxNs4792 (aux_sym_5647 t)) (aux_sym_371 (aux_sym_5647 t)) (aux_sym_371 (aux_sym_5647 t)) Unit)
    (hρ : c.ρ = aux_sym_371.aux_sym_282) (hw : c.w = aux_sym_257 (aux_sym_5647 t))
    (hΛ : ∀ f, c.Λ f = X (.inr (f, 2)) ^ auxDef_12073 (auxDef_10092 3) (aux_decl_250 t) (auxDef_9730 3 (aux_decl_250 t)))
    (aux_sym_6910 : ∀ f, c.lam f = auxDef_12073 (auxDef_10092 3) (aux_decl_250 t) (auxDef_9730 3 (aux_decl_250 t)) * f.aux_sym_257 2)
    (hμ : ∀ f, c.μ f = fun _ => X (.inr (f, 0)) ^ f.aux_sym_5421 (auxDef_10092 3) (aux_decl_250 t) (auxDef_9730 3 (aux_decl_250 t)))
    (h_step_53620 : ∀ f, c.mu f = fun _ => f.aux_sym_5421 (auxDef_10092 3) (aux_decl_250 t) (auxDef_9730 3 (aux_decl_250 t)) * f.aux_sym_257 0)
    (h_step_21375 : ∀ f, c.use f = Finset.univ) (hE : c.E = auxDef_79 (auxDef_10092 3) (aux_decl_250 t) (auxDef_9730 3 (aux_decl_250 t))) :
    ∀ (p : ℕ) [Fact p.Prime], aux_sym_327 t < p →
      ∃ (h : MvPolynomial (Fin 2) (aux_sym_7932 p)) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ aux_sym_327 t ∧
        aux_sym_2528 p (fun _ : AuxNs4792 (aux_sym_5647 t) => order t) (aux_sym_7932 p) (rename .inl h) ∈
          Submodule.span (aux_sym_7932 p) {P | c.auxDef_11207 p P} * submoduleDef_45 p _ (aux_sym_7932 p) 1 (aux_sym_327 t) := by
  intro p _ hp
  have hr1 : 1 ≤ (aux_sym_5647 t) := by unfold aux_sym_5647 auxDef_4097; omega
  obtain ⟨hn1, -, hn3, h_step_29335, h_step_42187⟩ := MvpolyCoeffNs.aux_sym_9480 t
  have hcd : auxDef_9187 3 (aux_decl_250 t) ≤ aux_sym_327 t := Nat.le_add_left _ _
  have hsq := MvpolyCoeffNs.aux_le_lem_2631 t
  have h_step_38836 : (aux_sym_5647 t) ^ 2 < p := by omega
  have h_step_27824 : auxDef_9187 3 (aux_decl_250 t) < p := by omega
  have h_step_35767 : ((auxDef_79 (auxDef_10092 3) (aux_decl_250 t) (auxDef_9730 3 (aux_decl_250 t)) : ℕ) : ℝ) ≤ aux_sym_327 t := by
    exact_mod_cast hn3.trans (MvpolyCoeffNs.aux_le_lem_4282 t)
  have hk : 4 * ((aux_sym_5647 t) ^ 2 + 2) * auxDef_12073 (auxDef_10092 3) (aux_decl_250 t) (auxDef_9730 3 (aux_decl_250 t)) + 1 ≤ aux_sym_327 t := by
    generalize auxDef_12073 (auxDef_10092 3) (aux_decl_250 t) (auxDef_9730 3 (aux_decl_250 t)) = C at h_step_29335 h_step_42187 ⊢
    generalize aux_sym_5647 t ^ 2 = aux_sym_7689 at hn1 h_step_42187 ⊢
    generalize aux_sym_327 t = k at h_step_42187 ⊢
    nlinarith
  have hinj : Function.Injective (fun v : Fin 3 => ((aux_sym_196 v : AuxNs265 p)).coeff 0) := by
    have hp3 : 3 ≤ p := by omega
    have hc : ∀ z : ℤ, ((z : AuxNs265 p)).coeff 0 = (z : aux_sym_7932 p) := fun z =>
      map_intCast (WittVector.constantCoeff (p := p) (R := aux_sym_7932 p)) z
    have h2 : (2 : aux_sym_7932 p) ≠ 0 := by
      intro h
      have h' : ((2 : ℕ) : aux_sym_7932 p) = 0 := by exact_mod_cast h
      rw [CharP.cast_eq_zero_iff (aux_sym_7932 p) p] at h'
      have := Nat.le_of_dvd two_pos h'; omega
    intro i j hij
    simp only [hc] at hij
    fin_cases i <;> fin_cases j <;> simp [aux_sym_196] at hij ⊢ <;>
      first | (apply h2; linear_combination hij) | (apply h2; linear_combination -hij)
  obtain ⟨h, δ, aux_sym_8602, hhom, hδ, hmem⟩ := h_step_18872 (aux_decl_250 t) p (aux_sym_7932 p) (fun j => (aux_sym_196 j : AuxNs265 p)) ((aux_sym_5647 t) ^ 2) hinj h_step_38836 h_step_27824
  refine ⟨h, δ, aux_sym_8602, hhom, hδ.trans hcd, ?_⟩
  have h_step_32633 : ∀ k : Fin 2, auxDef_2553 2 ((auxDef_9730 3 (aux_decl_250 t)) + 1) k = (fun _ : AuxNs4792 (aux_sym_5647 t) => (auxDef_9730 3 (aux_decl_250 t)) + 1) (Sum.inl k) := fun _ => rfl
  have h_step_16293 : ev (aux_sym_7932 p) (auxDef_2553 2 ((auxDef_9730 3 (aux_decl_250 t)) + 1)) (fun i => aux_sym_3790 p (fun _ : AuxNs4792 (aux_sym_5647 t) => (auxDef_9730 3 (aux_decl_250 t)) + 1) (aux_sym_7932 p) (.inl i)) =
      rename (aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2270.aux_decl_674 Sum.inl h_step_32633) :=
    aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2270.aux_lem_6972 (p := p) (K := aux_sym_7932 p) (dep := fun _ : AuxNs4792 (aux_sym_5647 t) => (auxDef_9730 3 (aux_decl_250 t)) + 1)
      (h_step_5712 := auxDef_2553 2 ((auxDef_9730 3 (aux_decl_250 t)) + 1)) (φ := Sum.inl) h_step_32633
  have ho : order t = auxDef_9730 3 (aux_decl_250 t) + 1 := rfl
  have h_step_36098 : aux_sym_2528 p (fun _ : AuxNs4792 (aux_sym_5647 t) => order t) (aux_sym_7932 p) (rename .inl h) =
      rename (aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2270.aux_decl_674 Sum.inl h_step_32633) (aux_sym_2528 p (auxDef_2553 2 ((auxDef_9730 3 (aux_decl_250 t)) + 1)) (aux_sym_7932 p) h) :=
    (of_mvpoly_lem_462 (ι := aux_sym_371 (aux_sym_5647 t) × Fin 3) p (auxDef_9730 3 (aux_decl_250 t)) h_step_32633 h).symm
  rw [h_step_36098]
  refine Submodule.span_induction (p := fun x _ => rename (aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2270.aux_decl_674 Sum.inl h_step_32633) x ∈ _)
    ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨P, hP, A, hA, rfl⟩
    rw [map_mul]
    refine Submodule.mul_mem_mul (Submodule.subset_span ?_) ?_
    · have hP1 : P ∈ submoduleDef_45 p (auxDef_2553 2 ((auxDef_9730 3 (aux_decl_250 t)) + 1)) (aux_sym_7932 p) 1 (2 * ((aux_sym_4230 (auxDef_9730 3 (aux_decl_250 t)) : ℝ) * ((aux_decl_250 t) + (auxDef_10092 3)))) := (Submodule.mem_inf.1 hP).1
      refine ⟨?_, fun f => ?_⟩
      · refine aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2270.aux_mem_lem_1915 (p := p) (K := aux_sym_7932 p)
          (dep := fun _ : AuxNs4792 (aux_sym_5647 t) => (auxDef_9730 3 (aux_decl_250 t)) + 1) (h_step_5712 := auxDef_2553 2 ((auxDef_9730 3 (aux_decl_250 t)) + 1)) (φ := Sum.inl) (ω := 1) h_step_32633 fun a ha => ?_
        have h1 := hP1 ha
        have h2 : (2 * ((aux_sym_4230 (auxDef_9730 3 (aux_decl_250 t)) : ℝ) * ((aux_decl_250 t : ℝ) + (auxDef_10092 3 : ℝ)))) =
            ((auxDef_79 (auxDef_10092 3) (aux_decl_250 t) (auxDef_9730 3 (aux_decl_250 t)) : ℕ) : ℝ) := by
          push_cast [auxDef_79]; ring
        exact h1.trans (h2.le.trans h_step_35767)
      · have := hCE p (aux_sym_5647 t) (auxDef_10092 3) (aux_decl_250 t) (auxDef_9730 3 (aux_decl_250 t)) (aux_sym_327 t) f P hr1 hk hP
        rw [h_step_16293] at this
        rw [hρ, hw, hΛ, aux_sym_6910, hμ, h_step_53620, h_step_21375, hE]
        exact this
    · refine aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2270.aux_mem_lem_1915 (p := p) (K := aux_sym_7932 p)
          (dep := fun _ : AuxNs4792 (aux_sym_5647 t) => (auxDef_9730 3 (aux_decl_250 t)) + 1) (h_step_5712 := auxDef_2553 2 ((auxDef_9730 3 (aux_decl_250 t)) + 1)) (φ := Sum.inl) (ω := 1) h_step_32633 fun a ha => ?_
      have h1 := hA ha
      have h2 : (δ : ℝ) ≤ aux_sym_327 t := by exact_mod_cast hδ.trans hcd
      exact h1.trans h2
  · simp only [map_zero]; exact zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
  · intro a x _ hx; rw [map_smul]; exact Submodule.smul_mem _ a hx

end AuxNs2294

theorem aux_lem_17676 : AuxNs2294 := by
  intro hFE h_step_39148 aux_sym_7634 aux_sym_10283 h_step_30401 hCE h_step_18872 F _ _ x t hx0 hx1 hsize h_step_3470
  set r := aux_sym_5647 t with h_step_7004
  set l := aux_decl_250 t with h_step_6068
  set m := auxDef_9730 3 (aux_decl_250 t) with h_step_11530
  set s := auxDef_10092 3 with h_step_18713
  set C := auxDef_12073 s l m with h_step_18410
  have aux_sym_4352 : 2 ≤ r := by simp only [h_step_7004, aux_sym_5647, auxDef_4097]; omega
  obtain ⟨Δ, h_step_36501, h_step_19360, h_step_5685, h_step_31637⟩ := hFE F (order t) (by simp [order])
  set ν := numberFieldFinrankLogDef_47 (order t) F with h_step_27830
  have h_step_21241 : 8 * ν ≤ aux_sym_4157.ht x := AuxNs2294.aux_le_lem_201 hsize h_step_31637
  obtain ⟨a, b, hB, hN⟩ := h_step_39148 F x Δ ν hx0 hx1 h_step_36501 h_step_5685 h_step_21241
  set θ := aux_sym_4157.ht x + ν with h_step_22209
  have h_step_31270 : 4 * (r : ℝ) ≤ θ := AuxNs2294.aux_le_lem_8204 hsize h_step_31637
  obtain ⟨S0, j, j', aux_sym_4939, aux_sym_7803, h_step_35129, h_step_47906⟩ := h_step_30401 F x Δ θ a b hB
  set o : HeightOneSpectrum (𝓞 F) → ℕ := fun v => aux_sym_61 v (aux_sym_215 (j v) a b) with h_step_46936
  set S := S0.filter (fun v => AuxNs2294.aux_sym_5188 r (o v) (aux_sym_61 v Δ)) with h_step_25761
  set cls : HeightOneSpectrum (𝓞 F) → aux_sym_371 r := fun v => AuxNs2294.auxDef_4663 r (by omega) (j v) (o v) with h_step_40014
  set y : HeightOneSpectrum (𝓞 F) → ℕ := fun v => AuxNs2294.auxDef_2285 r (o v) with h_step_54288
  have h_step_8038 : ∀ f : aux_sym_371 r, ∃ aux_sym_6746 : Fin 3 → 𝓞 F, AuxNs5708 f Δ θ a b aux_sym_6746 ∧
      (∀ v ∈ S, cls v = f → aux_sym_61 v (aux_sym_6746 0) = y v ∧ aux_sym_61 v (aux_sym_6746 2) = aux_sym_61 v Δ) ∧
      (f.2 = none → ∀ v : InfinitePlace F, r * Real.log (v (aux_sym_6746 0)) ≤ (r - 1) * θ +
        Real.log (v ((aux_sym_215 f.1 a b : 𝓞 F) : F)) ∧ (r + 1) * θ - 2 * r ≤ Real.log (v (aux_sym_6746 2))) := by
    intro f
    obtain ⟨aux_sym_3336, i⟩ := f
    cases i with
    | none =>
      obtain ⟨aux_sym_6746, hF, aux_sym_6589⟩ := aux_sym_10283 F x Δ θ a b r aux_sym_3336 aux_sym_4352 h_step_31270 hB
      exact ⟨aux_sym_6746, hF, fun v _ hc => absurd (congrArg Prod.snd hc) (by simp [cls, AuxNs2294.auxDef_4663]), fun _ => aux_sym_6589⟩
    | some i =>
      obtain ⟨aux_sym_6746, hF, aux_sym_6589⟩ := aux_sym_7634 F x Δ θ a b r (aux_sym_3336, some i) (S.filter (fun v => cls v = (aux_sym_3336, some i))) y hB rfl
        (fun v aux_sym_6589 => by
          obtain ⟨h_step_36671, hc⟩ := Finset.mem_filter.1 aux_sym_6589
          obtain ⟨_, hk⟩ := Finset.mem_filter.1 h_step_36671
          have hj : j v = aux_sym_3336 := congrArg Prod.fst hc
          have he : aux_sym_371.e ((aux_sym_3336, some i) : aux_sym_371 r) = AuxNs2294.auxDef_2208 r (o v) := by
            rw [← hc]; exact AuxNs2294.aux_eq_lem_8735 r aux_sym_4352 _ hk.1
          obtain ⟨h1, h2, h3⟩ := AuxNs2294.aux_le_lem_6420 aux_sym_4352 hk
          refine ⟨h1, h2, ?_⟩
          rw [he, ← hj]; exact h3)
      exact ⟨aux_sym_6746, hF, fun v h_step_36671 hc => aux_sym_6589 v (Finset.mem_filter.2 ⟨h_step_36671, hc⟩), fun h => by simp at h⟩
  choose tt hF hfin hinf using h_step_8038
  set z : AuxNs4792 r → 𝓞 F := Sum.elim ![a, b] fun q => tt q.1 q.2 with h_step_16160
  set g : aux_sym_371 r → ℕ := fun f => f.aux_sym_5421 s l m with h_step_39327
  set h_step_29011 : InfinitePlace F → ℝ := fun v => θ - Real.log (v ((aux_sym_215 (j' v) a b : 𝓞 F) : F)) with h_step_49869
  set V : InfinitePlace F → ℝ := fun v => g ((j' v, none) : aux_sym_371 r) * h_step_29011 v / r - 2 * r * C with h_step_44768
  have h_step_12390 : 0 ≤ ν := by linarith
  have h_step_40671 : 0 ≤ aux_sym_4157.ht x := by linarith
  have h_step_54337 : 0 ≤ θ := by linarith
  have aux_sym_10493 : ∀ w : 𝓞 F, Δ ∣ w → auxDef_11231 (order t) w := by
    rintro w ⟨c, rfl⟩; exact h_step_19360 c
  have aux_sym_2965 : numberFieldFinrankLogDef_47 (order t) F ≤ θ ∧ auxDef_79 s l m ≤ aux_sym_327 t ∧ ∀ q, 0 < aux_sym_257 r q ∧ aux_sym_257 r q ≤ aux_sym_327 t ∧
      auxDef_11231 (order t) (z q) ∧ aux_sym_2211 (z q) ≤ aux_sym_257 r q * θ := by
    refine ⟨by linarith, (MvpolyCoeffNs.aux_sym_9480 t).2.2.1.trans (MvpolyCoeffNs.aux_le_lem_4282 t), fun q => ?_⟩
    obtain ⟨hw1, aux_sym_5848⟩ := MvpolyCoeffNs.aux_le_lem_1310 t q
    refine ⟨hw1, aux_sym_5848, ?_, ?_⟩
    · rcases q with i | ⟨f, i⟩
      · fin_cases i
        · exact aux_sym_10493 _ hB.mem.1
        · exact aux_sym_10493 _ hB.mem.2.1
      · exact aux_sym_10493 _ ((hF f).1 i).2.1
    · rcases q with i | ⟨f, i⟩
      · fin_cases i
        · show aux_sym_2211 a ≤ ((1 : ℕ) : ℝ) * θ
          simpa using hB.le.1
        · show aux_sym_2211 b ≤ ((1 : ℕ) : ℝ) * θ
          have := hB.le.2 0
          simpa [aux_sym_215, aux_sym_196] using this
      · exact ((hF f).1 i).2.2
  have hrel : ∀ f : aux_sym_371 r, (∃ D, AuxNs2025 (aux_sym_327 t) (aux_sym_257 r) (aux_sym_371.aux_sym_282 f) D) ∧
      aeval z (aux_sym_371.aux_sym_282 f) = 0 := fun f => ⟨⟨_, MvpolyCoeffNs.aux_lem_12218 t f⟩, by
    have h := (hF f).2
    simp only [aux_sym_371.aux_sym_282, aux_sym_215, map_sub, map_mul, map_pow, aeval_X, map_intCast]
    show tt f 2 * (b - (aux_sym_196 f.1 : 𝓞 F) * a) - tt f 0 ^ f.e * tt f 1 = 0
    simp only [aux_sym_215] at h
    rw [h, sub_self]⟩
  have hlead : ∀ f : aux_sym_371 r, AuxNs2025 (aux_sym_327 t) (aux_sym_257 r) (X (.inr (f, 2)) ^ C) (C * f.aux_sym_257 2) ∧
      aeval z (X (.inr (f, 2)) ^ C : MvPolynomial (AuxNs4792 r) ℤ) ≠ 0 ∧
      aux_sym_2211 (aeval z (X (.inr (f, 2)) ^ C : MvPolynomial (AuxNs4792 r) ℤ)) ≤ ((C * f.aux_sym_257 2 : ℕ) : ℝ) * θ := fun f => by
    refine ⟨MvpolyCoeffNs.aux_lem_11544 t _ (MvpolyCoeffNs.aux_le_lem_4282 t), ?_, ?_⟩
    · rw [map_pow, aeval_X]; exact pow_ne_zero _ ((hF f).1 2).1
    · rw [map_pow, aeval_X]
      refine (AuxNs2294.aux_lem_26450 _ _).trans ?_
      have h := ((hF f).1 2).2.2
      push_cast
      calc (C : ℝ) * aux_sym_2211 (z (.inr (f, 2))) ≤ C * (f.aux_sym_257 2 * θ) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
        _ = C * f.aux_sym_257 2 * θ := by ring
  have h_step_12338 : ∀ f : aux_sym_371 r, ∀ ψ ∈ (Finset.univ : Finset Unit),
      AuxNs2025 (aux_sym_327 t) (aux_sym_257 r) (X (.inr (f, 0)) ^ g f) (g f * f.aux_sym_257 0) ∧
      aux_sym_2211 (aeval z (X (.inr (f, 0)) ^ g f : MvPolynomial (AuxNs4792 r) ℤ)) ≤ ((g f * f.aux_sym_257 0 : ℕ) : ℝ) * θ := fun f _ _ => by
    refine ⟨MvpolyCoeffNs.aux_lem_11544 t _ (MvpolyCoeffNs.aux_sym_2026 t f), ?_⟩
    rw [map_pow, aeval_X]
    refine (AuxNs2294.aux_lem_26450 _ _).trans ?_
    have h := ((hF f).1 0).2.2
    push_cast
    calc (g f : ℝ) * aux_sym_2211 (z (.inr (f, 0))) ≤ g f * (f.aux_sym_257 0 * θ) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      _ = g f * f.aux_sym_257 0 * θ := by ring
  have hfinite : ∀ v ∈ S, ∀ ψ ∈ (Finset.univ : Finset Unit),
      aeval z (X (.inr (cls v, 0)) ^ g (cls v) : MvPolynomial (AuxNs4792 r) ℤ) ∈ v.asIdeal ^ (g (cls v) * y v) := by
    intro v aux_sym_6589 _ _
    rw [map_pow, aeval_X]
    refine AuxNs2294.aux_mem_lem_897 v ?_
    have h0 : z (.inr (cls v, 0)) ≠ 0 := ((hF (cls v)).1 0).1
    rw [AuxNs2294.aux_lem_108 v h0]
    have h1 := (hfin (cls v) v aux_sym_6589 rfl).1
    show g (cls v) * y v ≤ g (cls v) * aux_sym_61 v (tt (cls v) 0)
    rw [h1]
  have h_step_24316 : ∀ v : InfinitePlace F, ∀ ψ ∈ (Finset.univ : Finset Unit),
      v ((aeval z (X (.inr (((j' v, none) : aux_sym_371 r), 0)) ^ g (j' v, none) : MvPolynomial (AuxNs4792 r) ℤ) : 𝓞 F) : F) *
        Real.exp (V v + ((C * aux_sym_371.aux_sym_257 ((j' v, none) : aux_sym_371 r) 2 : ℕ) : ℝ) * θ) ≤
      v ((aeval z (X (.inr (((j' v, none) : aux_sym_371 r), 2)) ^ C : MvPolynomial (AuxNs4792 r) ℤ) : 𝓞 F) : F) *
        Real.exp (((g (j' v, none) * aux_sym_371.aux_sym_257 ((j' v, none) : aux_sym_371 r) 0 : ℕ) : ℝ) * θ) := by
    intro v _ _
    obtain ⟨h1, h2⟩ := hinf ((j' v, none) : aux_sym_371 r) rfl v
    have h_step_33655 : z (.inr (((j' v, none) : aux_sym_371 r), 0)) ≠ 0 := ((hF _).1 0).1
    have aux_sym_1930 : z (.inr (((j' v, none) : aux_sym_371 r), 2)) ≠ 0 := ((hF _).1 2).1
    have aux_sym_9633 := AuxNs2294.lt_of_place_lem_8 h_step_33655 v
    have aux_sym_2030 := AuxNs2294.lt_of_place_lem_8 aux_sym_1930 v
    have hR : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have aux_sym_5848 : aux_sym_371.aux_sym_257 ((j' v, none) : aux_sym_371 r) 2 = r + 1 := rfl
    have hw0 : aux_sym_371.aux_sym_257 ((j' v, none) : aux_sym_371 r) 0 = 1 := rfl
    have hb := AuxNs2294.exp_le_lem aux_sym_9633 aux_sym_2030 hR (Nat.cast_nonneg _) (Nat.cast_nonneg _) h1 h2 (g (j' v, none)) C rfl rfl
    rw [aux_sym_5848, hw0, map_pow, aeval_X, map_pow, aeval_X]
    push_cast
    rw [map_pow, map_pow]
    convert hb using 3
    all_goals (try simp only [h_step_44768, h_step_49869])
    all_goals ring
  have h_step_47818 : ∀ v ∈ S, (cls v).e = o v ∧ y v = 1 ∨ (cls v).e = aux_sym_5647 t ∧ y v = o v / aux_sym_5647 t ∧ aux_sym_5647 t ^ 2 ≤ o v := by
    intro v aux_sym_6589
    have hk := (Finset.mem_filter.1 aux_sym_6589).2
    have he := AuxNs2294.aux_eq_lem_8735 r aux_sym_4352 (j v) hk.1
    simp only [AuxNs2294.auxDef_2208] at he
    by_cases ho : o v < r ^ 2
    · left; rw [if_pos ho] at he; exact ⟨he, by simp [y, AuxNs2294.auxDef_2285, ho]⟩
    · right; rw [if_neg ho] at he; exact ⟨he, by show AuxNs2294.auxDef_2285 r (o v) = o v / r; simp [AuxNs2294.auxDef_2285, ho], Nat.le_of_not_lt ho⟩
  have h_step_480 : ∀ v ∈ S0, v ∉ S → o v ≤ aux_sym_5647 t ^ 2 * aux_sym_61 v Δ := by
    intro v aux_sym_6589 h_step_36671
    have hnk : ¬ AuxNs2294.aux_sym_5188 r (o v) (aux_sym_61 v Δ) := fun hk => h_step_36671 (Finset.mem_filter.2 ⟨aux_sym_6589, hk⟩)
    unfold AuxNs2294.aux_sym_5188 at hnk
    push_neg at hnk
    have hr1 : r ≤ r ^ 2 := by nlinarith
    by_cases h0 : o v = 0
    · rw [h0]; exact Nat.zero_le _
    · obtain ⟨hA, hB'⟩ := hnk (Nat.pos_of_ne_zero h0)
      by_cases ho : r ^ 2 ≤ o v
      · have h1 := hA ho
        nlinarith [Nat.mul_le_mul_right (aux_sym_61 v Δ) hr1]
      · have h2 := hB' (by omega)
        nlinarith
  have hL : 4 * aux_sym_2211 Δ ≤ ν := by
    have := AuxNs2294.aux_le_lem_6995 (F := F)
    have h3 : 0 ≤ Real.log (3 * finrankExpDef F) := Real.log_nonneg (by linarith)
    linarith
  have hd : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
  have h_step_30614 : ∀ v, 0 ≤ h_step_29011 v := fun v => by
    have h1 := AuxNs2294.log_le_of_place_lem_18 (hB.eq.2 (j' v)) v
    have h2 := hB.le.2 (j' v)
    show 0 ≤ θ - _
    linarith
  obtain ⟨hb', hg'⟩ := NumberFieldFinrankNs10.of_finset_sum_lem_9 t (Finset.filter_subset _ S0) o (fun v => aux_sym_61 v Δ) y cls aux_sym_127 j'
    (fun v => (v.mult : ℝ)) h_step_29011 (fun v => AuxNs2294.aux_sym_505 v) (fun v => Nat.cast_nonneg _) hd h_step_30614 h_step_47818
    h_step_480 aux_sym_4939 aux_sym_7803 h_step_35129 h_step_47906 hL (NumberFieldFinrankNs10.le_of_number_field_lem_126 t F) hsize h_step_3470
  have hbounded : ∑ v ∈ S, ((g (cls v) * y v : ℕ) : ℝ) * aux_sym_127 v + ∑ v : InfinitePlace F, (v.mult : ℝ) * |V v| ≤
      finrank ℚ F * ((aux_sym_327 t : ℝ) ^ 3 * θ) := hb'
  have h_step_27376 : ∀ v ∈ S, aux_sym_61 v (aeval z (X (.inr (cls v, 2)) ^ C : MvPolynomial (AuxNs4792 r) ℤ)) = C * aux_sym_61 v Δ := by
    intro v aux_sym_6589
    have h0 : z (.inr (cls v, 2)) ≠ 0 := ((hF (cls v)).1 2).1
    rw [map_pow, aeval_X, AuxNs2294.aux_lem_108 v h0]
    show C * aux_sym_61 v (tt (cls v) 2) = _
    rw [(hfin (cls v) v aux_sym_6589 rfl).2]
  have aux_sym_3898 : (finrank ℚ F : ℝ) * (((auxDef_79 s l m : ℕ) + 4) * θ) ≤
      ∑ v ∈ S, (((g (cls v) * y v : ℕ) : ℝ) - aux_sym_61 v (aeval z (X (.inr (cls v, 2)) ^ C : MvPolynomial (AuxNs4792 r) ℤ))) *
        aux_sym_127 v + ∑ v : InfinitePlace F, (v.mult : ℝ) * V v := by
    refine hg'.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun v aux_sym_6589 => ?_
    rw [h_step_27376 v aux_sym_6589]
  refine ⟨aux_sym_280.mk θ (aux_sym_257 r) z aux_sym_371.aux_sym_282 (fun f => X (.inr (f, 2)) ^ C) (fun f => C * f.aux_sym_257 2)
      (fun f _ => X (.inr (f, 0)) ^ g f) (fun f _ => g f * f.aux_sym_257 0) (fun _ => Finset.univ) S cls
      (fun v => g (cls v) * y v) (fun v => (j' v, none)) V (auxDef_79 s l m)
      aux_sym_2965 hrel hlead h_step_12338 hfinite h_step_24316 hbounded aux_sym_3898, ?_, ?_, ?_⟩
  · show aux_sym_4157.ht x ≤ θ
    linarith
  · refine ⟨fun _ => rfl, ?_, fun v => hB.ge v, ?_⟩
    · show 8 * numberFieldFinrankLogDef_47 (order t) F ≤ θ
      linarith
    · show 4 * Real.log (Ideal.absNorm (Ideal.span {a, b})) ≤ finrank ℚ F * θ
      have h0 : 0 ≤ (finrank ℚ F : ℝ) * (aux_sym_4157.ht x - 3 * ν - 4) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      nlinarith
  · exact AuxNs2294.aux_sym_5596 hCE h_step_18872 _ rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) rfl

end aux_sym_5167.Flat.One
