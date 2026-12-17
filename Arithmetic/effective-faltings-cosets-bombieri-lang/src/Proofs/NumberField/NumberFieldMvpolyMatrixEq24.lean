import Proofs.NumberField.NumberFieldMvpolyMatrixLe27
import Proofs.NumberField.NumberFieldMvpolyMatrix73

namespace AuxNs6749

open MvPolynomial NumberField Height Module Function Set

variable {ι B K : Type} [DecidableEq B] [Field K] {r : ℕ}

private theorem finsupp_sum_eq_lem_20 (β : ι → B) (d : ι →₀ ℕ) (b : B) :
    Finsupp.weight (fun l => (Pi.single (β l) 1 : B → ℕ)) d b = ∑ l ∈ d.support,
      if b = β l then d l else 0 := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem mvpoly_aeval_eq_lem_128 {H : MvPolynomial (Fin r × ι) K} {k : Fin r → ℕ}
    (h : H.IsWeightedHomogeneous (fun l => Pi.single l.1 1) k) (x : Fin r → ι → K) (j : Fin r) :
    (aeval (fun v : Fin r × ι => if j = v.1 then X v.2 else C (x v.1 v.2)) H : MvPolynomial ι
      K).IsHomogeneous (k j) := by
  rw [H.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  rw [aeval_monomial, ← h (mem_support_iff.1 hd), finsupp_sum_eq_lem_20, algebraMap_eq, Finsupp.prod]
  refine IsHomogeneous.C_mul (IsHomogeneous.prod _ _ _ fun v _ => ?_) _
  split_ifs
  · exact isHomogeneous_X_pow _ _
  · rw [← map_pow]
    exact isHomogeneous_C _ _

private theorem mvpoly_aeval_eq_lem_135 (H : MvPolynomial (Fin r × ι) K) (x : Fin r → ι → K) (j : Fin r) (y : ι →
    K) :
    eval y (aeval (fun v : Fin r × ι => if j = v.1 then X v.2 else C (x v.1 v.2)) H : MvPolynomial ι
      K) =
      eval (fun v => update x j y v.1 v.2) H := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
    simp only [map_mul, hp, aeval_X, eval_X]
    congr 1
    split_ifs with aux_sym_6589
    · subst aux_sym_6589
      simp
    · simp [update_of_ne (Ne.symm aux_sym_6589)]

theorem AuxNs558.eval_of_mvpoly_lem_11 [Fintype B] {β : ι → B} {H : MvPolynomial ι K} (h : AuxNs558 β H)
    {κ : B → K}
    (hκ : ∀ b, κ b ≠ 0) (x : ι → K) : eval (fun l => κ (β l) * x l) H = 0 ↔ eval x H = 0 := by
  obtain ⟨k, hk⟩ := h
  have key : eval (fun l => κ (β l) * x l) H = (∏ b, κ b ^ k b) * eval x H := by
    rw [eval_eq, eval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have h1 : ∏ b, κ b ^ k b = ∏ l ∈ d.support, κ (β l) ^ d l := by
      rw [← hk (mem_support_iff.1 hd)]
      simp only [finsupp_sum_eq_lem_20, ← Finset.prod_pow_eq_pow_sum]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun l _ => ?_
      simp [pow_ite]
    simp only [mul_pow, Finset.prod_mul_distrib, h1]
    ring
  rw [key, mul_eq_zero, or_iff_right (Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (hκ b))]

theorem AuxNs558.eval_eq_zero_of_mvpoly_lem_2 {S T : Set (ι → K)} {k : ℕ}
    (hST : ∀ (Q : MvPolynomial ι K) (n : ℕ), n ≤ k → Q.IsHomogeneous n → (∀ x ∈ S, eval x Q = 0) →
      ∀ x ∈ T, eval x Q = 0)
    {H : MvPolynomial (Fin r × ι) K} (h : AuxNs558 Prod.fst H) (hk : H.totalDegree ≤ k)
    (hS : ∀ x : Fin r → ι → K, (∀ j, x j ∈ S) → eval (fun v => x v.1 v.2) H = 0)
    (x : Fin r → ι → K) (hx : ∀ j, x j ∈ T) : eval (fun v => x v.1 v.2) H = 0 := by
  obtain ⟨m, hm⟩ := h
  rcases eq_or_ne H 0 with rfl | h0
  · simp
  have hle : ∀ j, m j ≤ k := fun j => by
    obtain ⟨d, hd⟩ := exists_coeff_ne_zero h0
    rw [← hm hd, finsupp_sum_eq_lem_20]
    refine le_trans ?_ ((le_totalDegree (mem_support_iff.2 hd)).trans hk)
    refine Finset.sum_le_sum fun l _ => ?_
    split_ifs <;> simp
  have key : ∀ (s : Finset (Fin r)) (x : Fin r → ι → K), (∀ j ∈ s, x j ∈ T) → (∀ j ∉ s, x j ∈ S) →
      eval (fun v => x v.1 v.2) H = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun x _ h2 => hS x fun j => h2 j (Finset.notMem_empty j)
    | insert j s hj ih =>
      intro x h1 h2
      have := hST _ _ (hle j) (mvpoly_aeval_eq_lem_128 hm x j) (fun y hy =>
        ?_) (x j) (h1 j (Finset.mem_insert_self j s))
      · rwa [mvpoly_aeval_eq_lem_135, update_eq_self] at this
      · rw [mvpoly_aeval_eq_lem_135]
        refine ih _ (fun i hi => ?_) fun i hi => ?_
        · rw [update_of_ne (by rintro rfl; exact hj hi)]
          exact h1 i (Finset.mem_insert_of_mem hi)
        · rcases eq_or_ne i j with rfl | hij
          · rwa [update_self]
          · rw [update_of_ne hij]
            exact h2 i (by simp [hij, hi])
  exact key Finset.univ x (fun j _ => hx j) fun j hj => absurd (Finset.mem_univ j) hj

theorem AuxNs558.eval_ne_zero_lem_2 [Infinite K] {A : Type} {p : A → ι → K}
    (hp : ∀ (Q : MvPolynomial ι K) (n : ℕ), Q.IsHomogeneous n → (∀ a, eval (p a) Q = 0) → Q = 0)
    {H : MvPolynomial (Fin r × ι) K} (h : AuxNs558 Prod.fst H) (h0 : H ≠ 0) :
    ∃ a : Fin r → A, eval (fun v => p (a v.1) v.2) H ≠ 0 := by
  by_contra aux_sym_8036
  push Not at aux_sym_8036
  refine h0 (MvPolynomial.funext fun y => ?_)
  rw [map_zero]
  refine h.eval_eq_zero_of_mvpoly_lem_2 (S := range p) (T := univ) (fun Q n _ hQ hz z _ =>
    ?_) le_rfl (fun x hx => ?_)
    (fun j l => y (j, l)) fun _ => mem_univ _
  · rw [hp Q n hQ fun a => hz _ (mem_range_self a), map_zero]
  · choose a ha using hx
    simpa only [ha] using aux_sym_8036 a

end AuxNs6749

section

open aux_sym_4781.AuxNs25 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open AuxNs6749 AuxNs2565 MvPolynomial NumberField Height Module Function Set

theorem card_lem_4 (g N : ℕ) : Fintype.card (auxDef_246 (Fin g) N) = N ^ (2 * g) := by
  simp [two_mul, pow_add]

section
variable {ι B L : Type} [DecidableEq B] [Field L]

private theorem of_mvpoly_ring_hom_lem_5 (i : L →+* ℂ) {β : ι → B} {Q : MvPolynomial ι L} (h : AuxNs558 β Q) :
    AuxNs558 β (map i Q) :=
  let _ := i.toAlgebra
  h.map i

private theorem eval_of_mvpoly_ring_hom_lem [Fintype B] (i : L →+* ℂ) {β : ι → B} {Q : MvPolynomial ι L}
    (h : AuxNs558 β Q) {κ : B → ℂ}
    (hκ : ∀ b, κ b ≠ 0) (x : ι → L) :
      eval (fun l => κ (β l) * i (x l)) (map i Q) = 0 ↔ eval x Q = 0 := by
  rw [(of_mvpoly_ring_hom_lem_5 i h).eval_of_mvpoly_lem_11 hκ]
  exact .trans (by rw [map_eval]; rfl) (_root_.map_eq_zero i)

theorem AuxNs352.aux_sym_8031 {i : L →+* ℂ} {x : ι → L} {p : ι → ℂ} (h : AuxNs352 i x p)
    {Q : MvPolynomial ι L} {n : ℕ} (hQ : Q.IsHomogeneous n) :
      eval p (map i Q) = 0 ↔ eval x Q = 0 := by
  obtain ⟨κ, hκ, rfl⟩ := h
  exact eval_of_mvpoly_ring_hom_lem i (iff_of_mvpoly_lem_39.2 ⟨n, hQ⟩) (κ := fun _ => κ) (fun _ => hκ) x

end

variable {g N M c d k r : ℕ} {L : Type} [Field L] [NumberField L] {z : AuxNs4635 g M L}
  {f : Option (Fin g) → auxDef_246 (Fin g) N} {ρ : auxDef_246 (Fin g) N →
    (Fin d → Option (Option (Fin g))) → L}

theorem AuxNs2320.aux_sym_104 (h : AuxNs2320) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (h_step_54887 : AuxNs628 Ω) (hN : Even N) (hM : M ≠ 0)
    (hk : N * k.factorial ∣ M) {J : Type} (s : Finset J) (H : J →
      MvPolynomial (Fin r × auxDef_246 (Fin g) N) ℂ)
    (hs : ∑ j ∈ s, (H j).totalDegree ≤ k) (hH : ∀ j ∈ s, AuxNs558 Prod.fst (H j) ∧
      ∃ a : Fin r → auxDef_5114 (Fin g), eval (fun v => aux_sym_296 N Ω (a v.1) v.2) (H j) ≠ 0) :
    ∃ l : Fin r → _, ∀ j ∈ s, eval (fun v => aux_sym_296 N Ω (aux_decl_185 M (l v.1)) v.2) (H j) ≠ 0 := by
  classical
  obtain ⟨l, hl⟩ := h g N M k r Ω (s.image H) h_step_54887 hN hM hk
    ((Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans hs)
      (Finset.forall_mem_image.2 hH)
  exact ⟨l, fun j hj => hl _ (Finset.mem_image_of_mem H hj)⟩

variable (z f ρ) in
def mvpolyEvalDef_12 : Set (auxDef_246 (Fin g) N → L) :=
  {x | ∃ l, AuxNs352 z.i x (aux_sym_296 N z.Ω (aux_decl_185 M l)) ∧ logHeight x ≤ logHeight z.y ∧
    ∀ b ∉ range f, eval x (pderiv b (aux_sym_4716 f b (ρ b))) ≠ 0}

theorem of_mvpoly_complex_lem_5 (hT : numberFieldDef_16) (hD : AuxNs2320) (hN : Even N) (hM : M ≠ 0)
    {a : ℕ}
    (hk : N * k.factorial ∣ M) (ha : a + r * N ^ (2 * g) * d ≤ k)
    (hf : ∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n, Q.IsHomogeneous n →
      (∀ a, eval (aux_sym_296 N z.Ω a ∘ f) Q = 0) → Q = 0)
    (hρ : ∀ b ∉ range f, ∃ a, eval (aux_sym_296 N z.Ω a) (pderiv b (map z.i (aux_sym_4716 f b (ρ b)))) ≠ 0) :
    AuxNs6749.AuxNs235 r a f (mvpolyEvalDef_12 z f ρ) := by
  classical
  intro S hS h
  have hom (b) : (pderiv b (aux_sym_4716 f b (ρ b))).IsHomogeneous (d - 1) :=
    (of_option_lem_32 b (ρ b)).pderiv
  have d₁ (H : MvPolynomial (Fin r × Option (Fin g)) L) :
      (rename (Prod.map id f) (map z.i H)).totalDegree ≤ H.totalDegree :=
    (totalDegree_rename_le _ _).trans (Finset.sup_mono (support_map_subset _ _))
  have d₂ (v : Fin r × auxDef_246 (Fin g) N) :
      (rename (Prod.mk v.1) (map z.i (pderiv v.2 (aux_sym_4716 f v.2 (ρ v.2))))).totalDegree ≤ d :=
    (totalDegree_rename_le _ _).trans (((hom v.2).map z.i).totalDegree_le.trans (Nat.sub_le _ _))
  obtain ⟨l, hl⟩ := hD.aux_sym_104 z.aux_sym_5808 hN hM hk
    (S.disjSum (Finset.univ.filter fun v : Fin r × auxDef_246 (Fin g) N => v.2 ∉ range f))
    (Sum.elim (fun H => rename (Prod.map id f) (map z.i H))
      fun v => rename (Prod.mk v.1) (map z.i (pderiv v.2 (aux_sym_4716 f v.2 (ρ v.2))))) (by
      rw [Finset.sum_disjSum]
      simp only [Sum.elim_inl, Sum.elim_inr]
      refine (add_le_add ((Finset.sum_le_sum fun H _ => d₁ H).trans hS)
        ((Finset.sum_le_card_nsmul _ _ d fun v _ => d₂ v).trans (Nat.mul_le_mul_right d ?_))).trans
          ha
      exact (Finset.card_le_univ _).trans_eq (by
        rw [Fintype.card_prod, card_lem_4, Fintype.card_fin])) (by
      rintro (H | v) m
      · obtain ⟨h0, hb⟩ := h H (Finset.inl_mem_disjSum.1 m)
        obtain ⟨a, ha⟩ :=
          (of_mvpoly_ring_hom_lem_5 z.i hb).eval_ne_zero_lem_2 (p := fun a => aux_sym_296 N z.Ω a ∘ f) hf
          ((map_ne_zero_iff _ (map_injective z.i z.i.injective)).2 h0)
        exact ⟨(of_mvpoly_ring_hom_lem_5 z.i hb).rename (φ := Prod.map id f) (β' := Prod.fst) id fun _ => rfl, a,
          by rwa [Sum.elim_inl, eval_rename]⟩
      · obtain ⟨a, ha⟩ := hρ v.2 (Finset.mem_filter.1 (Finset.inr_mem_disjSum.1 m)).2
        refine ⟨(iff_of_mvpoly_lem_39.2 ⟨_, (hom v.2).map z.i⟩).rename (φ := Prod.mk v.1) (β' :=
          Prod.fst) (fun _ => v.1)
          fun _ => rfl, fun _ => a, ?_⟩
        rwa [Sum.elim_inr, eval_rename, ← pderiv_map])
  choose x hx hh using fun j => hT g N M L z hM ((dvd_mul_right _ _).trans hk) (l j)
  refine ⟨x, fun j => ⟨l j, hx j, hh j, fun b hb => mt ((hx j).aux_sym_8031 (hom b)).2 ?_⟩,
    fun H m => ?_⟩
  · have := hl (.inr (j, b)) (Finset.inr_mem_disjSum.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _,
      hb⟩))
    rwa [Sum.elim_inr, eval_rename] at this
  · have := hl (.inl H) (Finset.inl_mem_disjSum.2 m)
    choose κ hκ e using hx
    rw [Sum.elim_inl, eval_rename] at this
    refine mt (eval_of_mvpoly_ring_hom_lem z.i (h H m).2 hκ _).2 fun o => this ?_
    rw [← o]
    exact congrArg (MvPolynomial.eval · (map z.i H)) (funext fun v => congrFun (e v.1) (f v.2))

theorem finrank_le_of_eval_lem (hK : mvpolyMatrixComplexDef_36) (hI : matrixComplexDef_2 g N) (hH : numberFieldDef_87 g N M c)
    (hρ : ∀ b ∉ range f, ∀ a, eval (aux_sym_296 N z.Ω a) (map z.i (aux_sym_4716 f b (ρ b))) = 0)
    {x : auxDef_246 (Fin g) N → L} (hx : x ∈ mvpolyEvalDef_12 z f ρ) :
    AuxNs46 f (fun b => aux_sym_4716 f b (ρ b)) x ∧ logHeight x ≤ logHeight z.y ∧
      ∀ v, AuxNs146 f (fun b => aux_sym_4716 f b (ρ b)) x v →
        (g + 2) * logHeight z.y - c * finrank ℚ L ≤ logHeight (aux_decl_650 v) := by
  obtain ⟨l, hl, hh, hs⟩ := hx
  have h (b) (hb : b ∉ range f) :
    eval x (aux_sym_4716 f b (ρ b)) = 0 ∧ eval x (pderiv b (aux_sym_4716 f b (ρ b))) ≠ 0 :=
    ⟨(hl.aux_sym_8031 (of_option_lem_32 b (ρ b))).1 (hρ b hb _), hs b hb⟩
  refine ⟨of_mvpoly_option_lem_3 h, hh, fun v aux_sym_6589 => sub_le_iff_le_add.2 (hH L z l _ ?_)⟩
  obtain ⟨κ, hκ, e⟩ := hl
  have := det_eq_of_mvpoly_matrix_lem z.i hκ h aux_sym_6589 (aux_sym_288 N z.Ω (aux_decl_185 M l)) fun b hb j => by
    rw [← e, ← eq_of_ring_hom_option_lem]
    exact hK g N d z.Ω _ z.aux_sym_5808 ((of_option_lem_32 b (ρ b)).map z.i) (hρ b hb) _ j
  exact ⟨_, fun o => hI z.Ω z.aux_sym_5808 (aux_decl_185 M l) (this.trans (by rw [o, zero_smul])), this⟩

theorem finset_sum_mem_lem_29 {e : ℕ → ℕ} {k C : ℕ → ℕ → ℕ} (hC : AuxNs2475 e C) (hK : mvpolyMatrixComplexDef_36)
    (hT : numberFieldDef_16) (hD : AuxNs2320) (hE : AuxNs1574 k) (h2 : Even N) (hI : matrixComplexDef_2 g N)
    (hM : M ≠ 0) (hd : N * (aux_sym_327 e (k g N) g N).factorial ∣ M) (hH : numberFieldDef_87 g N M c) :
    AuxNs1855 g M fun d => bound e (auxDef_11720 (k g N) g N) * (c + 1) * d +
      ∑ n ∈ Finset.range (bound e (auxDef_11720 (k g N) g N)), C n d := by
  intro L _ _ z
  obtain ⟨f, d, ρ, hk, hf, hz, hρ⟩ := hE g N M L z h2 hI hM
    ((Nat.mul_dvd_mul_left N (Nat.factorial_dvd_factorial (Nat.le_add_left _ _))).trans hd)
  generalize k g N = k at hd hk hz ⊢
  have inj : Injective f := fun i j o => X_injective (R := ℂ) (sub_eq_zero.1 (hf _ 1
    ((isHomogeneous_X ℂ i).sub (isHomogeneous_X ℂ j)) fun a => by simp [o]))
  have aux_sym_5944 : Fintype.card (auxDef_246 (Fin g) N × (Fin d → Option (Option (Fin g)))) ≤ aux_decl_430 k g
    N := by
    rw [Fintype.card_prod, card_lem_4, Fintype.card_fun, Fintype.card_option, Fintype.card_option,
      Fintype.card_fin,
      Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hk)
  have h := finset_card_le_lem_32 (n := auxDef_11720 k g N) (r := aux_sym_5050 k g N) (R := aux_sym_10631 d f)
    (z := fun s : _ × _ => ρ s.1 s.2) hC inj (by rw [card_lem_4, auxDef_11720]; omega) (by
      rw [auxDef_11720]; omega)
    (fun b _ => aux_lem_5524 (by rw [auxDef_11720]; omega) b) (logHeight_nonneg z.y)
    (fun x hx => by
      simp only [eq_of_option_lem_74]
      exact finrank_le_of_eval_lem hK hI hH (fun b hb => by rw [eq_of_ring_hom_option_lem]; exact (hρ b hb).1) hx)
    (of_mvpoly_complex_lem_5 hT hD h2 hM hd (by
      have := Nat.mul_le_mul_left (aux_sym_5050 k g N * N ^ (2 * g)) hk
      rw [aux_sym_327]
      omega) hf fun b hb => by rw [eq_of_ring_hom_option_lem]; exact (hρ b hb).2)
  have hr : (aux_sym_5050 k g N : ℝ) ≤ bound e (auxDef_11720 k g N) :=
    Nat.cast_le.2 (le_trans (by rw [auxDef_11720]; omega) (aux_le_lem_1851 e _))
  have hc : (aux_sym_5050 k g N : ℝ) = (aux_decl_430 k g N + 1) * k + 2 := by rw [aux_sym_5050]; push_cast; rfl
  have h1 : 0 ≤ Real.log |(discr L : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero L))
  have h3 := mul_le_mul (add_le_add_left (Nat.cast_le (α := ℝ).2 aux_sym_5944) 1) hz (logHeight_nonneg _) (by
    positivity)
  have h4 : (aux_sym_5050 k g N : ℝ) * (c + 1) * finrank ℚ L ≤
      bound e (auxDef_11720 k g N) * (c + 1) * finrank ℚ L * (1 + Real.log |(discr L : ℝ)|) :=
    le_trans (by gcongr) (le_mul_of_one_le_right (by positivity) (by linarith))
  rw [Fintype.card_option, Fintype.card_fin] at h
  rw [Nat.cast_add, add_mul]
  push_cast at h h4 ⊢
  rw [hc] at h h4
  have : (0 : ℝ) ≤ finrank ℚ L := by positivity
  linarith

theorem computable_lem_437 {k : ℕ → ℕ → ℕ} (hk : Computable₂ k) :
    (Computable fun p : ℕ × ℕ => aux_sym_5050 (k p.1 p.2) p.1 p.2) ∧
      Computable fun p : ℕ × ℕ => auxDef_11720 (k p.1 p.2) p.1 p.2 := by
  have hk : Computable fun p : ℕ × ℕ => k p.1 p.2 := hk
  have h₁ : Computable fun p : ℕ × ℕ => aux_decl_430 (k p.1 p.2) p.1 p.2 := by
    unfold aux_decl_430
    fun_prop
  have h₂ : Computable fun p : ℕ × ℕ => aux_sym_5050 (k p.1 p.2) p.1 p.2 :=
    ComputableListNs.computable_lem_674 (ComputableListNs.computable_lem_804
      (ComputableListNs.computable_lem_674 h₁ (.const 1)) hk) (.const 2)
  exact ⟨h₂, ComputableListNs.computable_lem_674 (ComputableListNs.computable_lem_674
    (ComputableListNs.computable_lem_674 (ComputableListNs.computable_lem_674 h₁
    (ComputableListNs.computable_lem_804 h₂ (by fun_prop))) h₂) hk) (.const 1)⟩

theorem aux_sym_7831 : AuxNs279 := by
  intro e k
  refine ⟨fun g N => (aux_sym_327 e (k g N) g N).factorial - 1, fun g N =>
    bound e (auxDef_11720 (k g N) g N),
    fun he hk => ?_, fun C hC hK hT hD hE g N c hN h2 hI hH => ?_⟩
  · obtain ⟨h₁, h₂⟩ := computable_lem_437 hk
    have h₃ := (computable_lem_816 he).comp h₂
    have h₄ : Computable fun p : ℕ × ℕ => aux_sym_327 e (k p.1 p.2) p.1 p.2 :=
      ComputableListNs.computable_lem_674 (ComputableListNs.computable_lem_674 h₃
        (ComputableListNs.computable_lem_804 (ComputableListNs.computable_lem_804 h₁ (by
          fun_prop)) hk)) hk
    exact ⟨ComputableListNs.computable_lem_190 (ComputableListNs.computable_lem_802 h₄) (.const 1), h₃⟩
  · exact finset_sum_mem_lem_29 hC hK hT hD hE h2 hI (mul_ne_zero hN (Nat.succ_ne_zero _))
      (by rw [Nat.sub_add_cancel (Nat.factorial_pos _)]) hH

end AuxNs4304

end
