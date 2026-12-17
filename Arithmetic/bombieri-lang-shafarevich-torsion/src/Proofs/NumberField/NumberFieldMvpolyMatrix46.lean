import Proofs.NumberField.NumberFieldMvpolyMatrix14
import Proofs.NumberField.NumberFieldMvpolyMatrix27
import Proofs.NumberField.NumberFieldMvpolyMatrix40
import Proofs.NumberField.NumberFieldMatrixFinrank2
import Proofs.MvPolynomial.MvpolyMatrixDetIff
import Proofs.Derivation.DerivationMvpolyMatrix43

namespace AuxNs4304

open AuxNs2092.K AuxNs6749 AuxNs401 MvPolynomial Height Module Function Set

variable {g N c k r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {F Λ : Type} [Field F] [NumberField F] {i : F →+* ℂ}
  {t : Λ → V (Fin g)} {x : Λ → aux_sym_6119 (Fin g) N → F} {μ : ℝ} {f : Option (Fin g) → aux_sym_6119 (Fin g) N}

theorem aux_lem_21154 (N₀ : N ≠ 0) (hN : Even N) : matrixComplexDef_2 g N := fun Ω h a z => by
  obtain ⟨m, rfl⟩ := hN.two_dvd
  have m₀ : m ≠ 0 := right_ne_zero_of_mul N₀
  have m₁ : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m₀
  let s (u : Fin 2) : Fin (2 * m) := ⟨u * m, Nat.mul_lt_mul_of_pos_right u.2 m₀.bot_lt⟩
  have e (b : aux_sym_6119 (Fin g) 2) : aux_sym_283 (s ∘ b.1, s ∘ b.2) = aux_sym_283 b := by ext <;> simp [aux_sym_283, s, mul_div_mul_right _ _ m₁]
  refine aux_lem_5712 g Ω h a (_root_.funext fun I => Eq.trans ?_ (congrFun z fun j => (s ∘ (I j).1, s ∘ (I j).2)))
  exact congrArg Matrix.det (Matrix.ext fun j l => by simp only [Matrix.submatrix_apply, aux_sym_288, Matrix.of_apply, e])

variable (N Ω f) in
def AuxNs670 : Prop :=
  ∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n, Q.IsHomogeneous n → (∀ a, eval (aux_sym_296 N Ω a ∘ f) Q = 0) → Q = 0

theorem aux_exists_lem_542 (h : aux_sym_4990 Ω) (N₀ : N ≠ 0) (hN : Even N) : ∃ f, AuxNs670 N Ω f :=
  aux_lem_15347 (p := aux_sym_296 N Ω) (aux_sym_288 N Ω) (aux_lem_1606 h hN id) (fun n Q => aux_lem_20555 g N n Ω Q h)
    fun a => ne_iff.1 (aux_lem_21154 N₀ hN Ω h a)

variable (N Ω t k) in
def AuxNs2506 : Prop := ∀ (Q : MvPolynomial (aux_sym_6119 (Fin g) N) ℂ) n, n ≤ k → Q.IsHomogeneous n →
  (∀ l, eval (aux_sym_296 N Ω (t l)) Q = 0) → ∀ a, eval (aux_sym_296 N Ω a) Q = 0

theorem AuxNs2506.aux_lem_26256 (dense : AuxNs2506 N k Ω t) (hk : auxDef_1742 g N ≤ k) (h : aux_sym_4990 Ω) (N₀ : N ≠ 0)
    (hN : Even N) (free : AuxNs670 N Ω f) (hx : ∀ l, AuxNs352 i (x l) (aux_sym_296 N Ω (t l))) (μ₀ : 0 ≤ μ)
    (low : ∀ l, logHeight (x l) ≤ μ) : ∃ ρ : aux_sym_6119 (Fin g) N → (Fin (auxDef_1742 g N) → Option (Option (Fin g))) → F,
      logHeight (fun s : _ × _ => ρ s.1 s.2) ≤ auxDef_10764 g N * (μ + finrank ℚ F) ∧ ∀ b ∉ range f,
        (∀ a, eval (aux_sym_296 N Ω a) (map i (aux_sym_4716 f b (ρ b))) = 0) ∧
          ∃ a, eval (aux_sym_296 N Ω a) (pderiv b (map i (aux_sym_4716 f b (ρ b)))) ≠ 0 := by
  obtain ⟨E, hE⟩ : ∃ E : aux_sym_6119 (Fin g) N → Option (Option (Fin g)) → _, E = fun b o => o.elim b f := ⟨_, rfl⟩
  choose Q Q₀ hQ aux_sym_6589 using fun b => aux_sym_3218 h hN N₀ (E b)
  rw [auxDef_10764]
  generalize auxDef_1742 g N = d at *
  choose R hR hw hs using fun b =>
    mvpoly_complex_ne_zero_lem_17 (aux_lem_1606 h hN (E b)) none (by subst hE; exact free) _ (Q b) (Q₀ b) (hQ b) (aux_sym_6589 b)
  choose ρ h_step_16186 aux_sym_5470 h_step_5528 h_step_19877 using fun b => mvpoly_finrank_ne_zero_of_number_field_lem_2 i (q := fun a => aux_sym_296 N Ω a ∘ E b) (t := t)
    (x := fun l => x l ∘ E b) μ₀ (fun l => (hx l).imp fun c hc => ⟨hc.1, congrArg (· ∘ E b) hc.2⟩)
    (fun l => (logHeight_comp_le _ _).trans (low l)) (fun u hu a => by
      have := dense _ _ hk (of_option_lem_32 (f := f) b u)
      simp only [aux_sym_4716, map_sum, map_mul, map_prod, eval_C, eval_X] at this
      subst hE
      exact this hu a) (hR b) (hw b) (hs b)
  subst hE
  refine ⟨ρ, ((sum_le_lem_397 ρ h_step_5528).trans (Finset.sum_le_sum fun b _ => h_step_19877 b)).trans ?_, fun b hb => ?_⟩
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_option,
      Fintype.card_option, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_pow]
    generalize (g + 2) ^ d = n
    generalize N ^ g * N ^ g = s
    push_cast
    nlinarith [show (0 : ℝ) ≤ s * n * (n * μ + d * finrank ℚ F) by positivity,
      show (0 : ℝ) ≤ d * (μ + finrank ℚ F) by positivity]
  · have e : map i (aux_sym_4716 f b (ρ b)) =
        rename (fun o : Option (Option (Fin g)) => o.elim b f) (∑ m, C (i (ρ b m)) * ∏ j, X (m j)) := by
      simp only [aux_sym_4716, map_sum, map_mul, map_prod, rename_C, rename_X, map_C, map_X]
    simp only [e, eval_rename, mvpoly_eval_eq_of_complex_lem_13 hb]
    exact ⟨h_step_16186 b, aux_sym_5470 b⟩

theorem AuxNs2506.aux_lem_168 (dense : AuxNs2506 N k Ω t) (h : aux_sym_4990 Ω) (hN : Even N) (free : AuxNs670 N Ω f)
    (hx : ∀ l, AuxNs352 i (x l) (aux_sym_296 N Ω (t l))) {D : MvPolynomial (aux_sym_6119 (Fin g) N) F} {d T : ℕ}
    (hD : D.IsHomogeneous d) (D₀ : ∃ a, eval (aux_sym_296 N Ω a) (map i D) ≠ 0) (hk : T + d ≤ k) :
    AuxNs6749.AuxNs235 r T f {y | y ∈ range x ∧ eval y D ≠ 0} := fun S hS hH => by
  by_contra! all
  choose! w hw using fun H m => (hH H m).2
  refine Finset.prod_ne_zero_iff.2 (fun H m => (hH H m).1) (MvPolynomial.funext fun y => ?_)
  rw [map_zero]
  refine AuxNs558.eval_eq_zero_of_mvpoly_lem_2 (S := (· ∘ f) '' {y | y ∈ range x ∧ eval y D ≠ 0}) (T := univ)
    (fun Q n hn hQ z y _ => ?_) ⟨_, IsWeightedHomogeneous.prod S _ w hw⟩ ((totalDegree_finsetProd S _).trans hS)
    (fun u hu => ?_) (fun j l => y (j, l)) fun _ => mem_univ _
  · have hom := hQ.rename_isHomogeneous (f := f)
    rw [map_injective i i.injective ((free _ n (hQ.map i) fun a => by_contra fun ne => ?_).trans (map_zero _).symm),
      map_zero]
    obtain ⟨a, ha⟩ := eval_ne_zero_of_mvpoly_complex_lem_3 h hN id (hom.map i) (hD.map i)
      ⟨a, by rwa [map_rename, eval_rename]⟩ D₀
    refine ha (dense _ _ (by omega) ((hom.map i).mul (hD.map i)) (fun l => ?_) a)
    rw [← map_mul, (hx l).aux_sym_8031 (hom.mul hD), map_mul, eval_rename]
    exact mul_eq_zero.2 (or_iff_not_imp_right.2 fun ne => z _ ⟨_, ⟨⟨l, rfl⟩, ne⟩, rfl⟩)
  · choose y hy e using hu
    obtain ⟨H, m, z⟩ := all y hy
    rw [map_prod]
    exact Finset.prod_eq_zero m (by simpa only [← e, comp_apply] using z)

def auxDef_8071 (g N r : ℕ) : ℕ := aux_decl_430 (auxDef_10764 g N) g N + r * N ^ (2 * g) + r + auxDef_10764 g N + 1

def auxDef_11806 (e : ℕ → ℕ) (g N r : ℕ) : ℕ := bound e (auxDef_8071 g N r) + (N ^ (2 * g) + 1) * auxDef_1742 g N

def auxDef_4748 (g N : ℕ) : ℕ := (aux_decl_430 (auxDef_10764 g N) g N + 1) * auxDef_10764 g N + 1

theorem AuxNs2506.finrank_le_lem_71 {e : ℕ → ℕ} {s : ℕ → ℝ} {τ : ℝ} (dense : AuxNs2506 N (auxDef_11806 e g N r) Ω t)
    (aux_sym_3533 : aevalDef_14 F e s) (hτ : ∀ m < bound e (auxDef_8071 g N r), s m ≤ τ) (aux_sym_5421 : numberFieldMatrixFinrankDef_13 g N c) (h : aux_sym_4990 Ω)
    (N₀ : N ≠ 0) (hN : Even N) (hx : ∀ l, AuxNs352 i (x l) (aux_sym_296 N Ω (t l))) (μ₀ : 0 ≤ μ)
    (low : ∀ l, logHeight (x l) ≤ μ) {y : aux_sym_6119 (Fin g) N → F} (hy : AuxNs352 i y (aux_sym_1156 N Ω)) :
    r * (logHeight y - c * finrank ℚ F) ≤ auxDef_4748 g N * (μ + finrank ℚ F) + τ := by
  classical
  obtain ⟨f, free⟩ := aux_exists_lem_542 h N₀ hN
  obtain ⟨ρ, hz, hρ⟩ := dense.aux_lem_26256 (le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))) h N₀ hN free
    hx μ₀ low
  have hk : auxDef_1742 g N ≤ auxDef_10764 g N := Nat.le_add_left _ _
  rw [auxDef_11806] at dense
  generalize auxDef_1742 g N = d at ρ hz hρ hk dense
  have inj : Injective f := fun i j o => X_injective (R := ℂ) (sub_eq_zero.1 (free _ 1
    ((isHomogeneous_X ℂ i).sub (isHomogeneous_X ℂ j)) fun a => by simp [o]))
  have aux_sym_5944 : Fintype.card (aux_sym_6119 (Fin g) N × (Fin d → Option (Option (Fin g)))) ≤ aux_decl_430 (auxDef_10764 g N) g N := by
    rw [Fintype.card_prod, card_lem_4, Fintype.card_fun, Fintype.card_option, Fintype.card_option, Fintype.card_fin,
      Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hk)
  have hom (b) := of_option_lem_32 (f := f) b (ρ b)
  have main := card_le_lem_405 (n := auxDef_8071 g N r) (r := r) (R := aux_sym_10631 d f) (z := fun s : _ × _ => ρ s.1 s.2)
    (η := logHeight y - c * finrank ℚ F) aux_sym_3533 inj (by rw [card_lem_4, auxDef_8071]; omega) (by rw [auxDef_8071]; omega)
    (fun b _ => aux_lem_5524 (by rw [auxDef_8071]; omega) b) μ₀ (by
      rintro _ ⟨⟨l, rfl⟩, ne⟩
      rw [map_prod, Finset.prod_ne_zero_iff] at ne
      have z (b) (hb : b ∉ range f) := And.intro (((hx l).aux_sym_8031 (hom b)).1 ((hρ b hb).1 _))
        (ne ⟨b, hb⟩ (Finset.mem_univ _))
      simp only [eq_of_option_lem_74]
      refine ⟨of_mvpoly_option_lem_3 z, low l, fun v aux_sym_6589 => ?_⟩
      obtain ⟨κ, hκ, q⟩ := hx l
      have := det_eq_of_mvpoly_matrix_lem i hκ z aux_sym_6589 (aux_sym_288 N Ω (t l)) fun b hb j => by
        rw [← q, ← eq_of_ring_hom_option_lem]
        exact aux_lem_20555 g N d Ω _ h ((hom b).map i) (hρ b hb).1 _ j
      have := aux_sym_5421 F i Ω (t l) y _ _ h hy (hx l)
        ⟨_, fun o => aux_lem_21154 N₀ hN Ω h (t l) (this.trans (by rw [o, zero_smul])), this⟩
      rw [Fintype.card_option, Fintype.card_fin]
      push_cast
      linarith)
    (dense.aux_lem_168 h hN free hx (IsHomogeneous.prod Finset.univ (fun b : {b // b ∉ range f} =>
      pderiv b.1 (aux_sym_4716 f b.1 (ρ b))) _ fun b _ => (hom b).pderiv)
      ((aux_lem_1606 h hN id {b // b ∉ range f} _ fun b => ⟨⟨_, ((hom b).map i).pderiv⟩, (hρ b b.2).2⟩).imp
        fun a ha => by simpa only [map_prod, Finset.prod_ne_zero_iff, ← pderiv_map, comp_id] using fun b _ => ha b) (by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← card_lem_4]
      exact add_le_add_right (Nat.mul_le_mul ((Fintype.card_subtype_le _).trans le_self_add) (Nat.sub_le _ _)) _)) hτ
  have := mul_le_mul (add_le_add_left (Nat.cast_le (α := ℝ).2 aux_sym_5944) 1) hz (logHeight_nonneg _) (by positivity)
  rw [auxDef_4748]
  push_cast
  linarith [show (0 : ℝ) ≤ finrank ℚ F by positivity]

end AuxNs4304
