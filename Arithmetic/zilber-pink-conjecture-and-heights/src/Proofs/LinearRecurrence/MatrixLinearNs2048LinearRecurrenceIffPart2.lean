import Mathlib
import Proofs.SchemesCurves.MatrixLinearNs2048ContEq14

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs2048

open ArtinGaloisNs1350 (CombinatoricsGraphNs618 AlgebraicNumbers MatrixLinearNs2814)

section h_step_hyp_56384
variable {T : CombinatoricsGraphNs618}

theorem linear_recurrence_iff_lem_92 {j : ℕ} {f : T.R} : T.PolynomialRingsNs64 j f ↔ ∀ (s : ℂˣ) x, T.ev (s • x) f = s.1 ^ j * T.ev x f := Iff.rfl

theorem linear_recurrence_eq_lem_466 (j : ℕ) : T.PolynomialRingsNs64 j 0 := linear_recurrence_iff_lem_92.2 fun s x => by simp

theorem linear_recurrence_eq_lem_684 : T.PolynomialRingsNs64 0 1 := linear_recurrence_iff_lem_92.2 fun s x => by simp

theorem linear_recurrence_eq_lem_880 (q : AlgebraicNumbers) : T.PolynomialRingsNs64 0 (algebraMap AlgebraicNumbers T.R q) := linear_recurrence_iff_lem_92.2 fun s x => by simp

theorem linear_recurrence_eq_lem_306 {i j : ℕ} {f g : T.R} (hf : T.PolynomialRingsNs64 i f) (hg : T.PolynomialRingsNs64 j g) : T.PolynomialRingsNs64 (i + j) (f * g) :=
  linear_recurrence_iff_lem_92.2 fun s x => by rw [map_mul, map_mul, linear_recurrence_iff_lem_92.1 hf s x, linear_recurrence_iff_lem_92.1 hg s x, pow_add]; ring

theorem linear_recurrence_eq_lem_256 {j : ℕ} {f g : T.R} (hf : T.PolynomialRingsNs64 j f) (hg : T.PolynomialRingsNs64 j g) : T.PolynomialRingsNs64 j (f + g) :=
  linear_recurrence_iff_lem_92.2 fun s x => by rw [map_add, map_add, linear_recurrence_iff_lem_92.1 hf s x, linear_recurrence_iff_lem_92.1 hg s x]; ring

theorem linear_recurrence_eq_lem_398 {j : ℕ} {f : T.R} (hf : T.PolynomialRingsNs64 j f) : T.PolynomialRingsNs64 j (-f) :=
  linear_recurrence_iff_lem_92.2 fun s x => by rw [map_neg, map_neg, linear_recurrence_iff_lem_92.1 hf s x]; ring

theorem abs_eq_lem_810 {j : ℕ} {f : T.R} (hf : T.PolynomialRingsNs64 j f) (n : ℕ) : T.PolynomialRingsNs64 (j * n) (f ^ n) := by
  induction n with
  | zero => simpa using (linear_recurrence_eq_lem_684 (T := T))
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact linear_recurrence_eq_lem_306 ih hf

theorem linear_recurrence_eq_zero_lem_72 {f : T.R} (h : ∀ x, T.ev x f = 0) : f = 0 := by
  by_contra hf
  have h1 : LinearIndepOn AlgebraicNumbers id ({f} : Set T.R) := (linearIndepOn_singleton_iff AlgebraicNumbers).2 hf
  have h3 := (linearIndepOn_singleton_iff ℂ).1 (T.ind _ h1)
  exact h3 (funext h)

theorem linear_recurrence_eq_zero_of_sum_lem_6 (N l : ℕ) (c : ℕ → ℂ) (A : ℂ)
    (h : ∀ s : ℂ, s ≠ 0 → ∑ i ∈ Finset.range N, s ^ i * c i = s ^ l * A) :
    (∀ i ∈ Finset.range N, c i = if i = l then A else 0) ∧ (l ∉ Finset.range N → A = 0) := by
  have hp0 : (∑ i ∈ Finset.range N, Polynomial.C (c i) * Polynomial.X ^ i - Polynomial.C A * Polynomial.X ^ l) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono (s := ({0}ᶜ : Set ℂ))
    · intro s hs
      show Polynomial.eval s _ = 0
      simp only [Polynomial.eval_sub, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [sub_eq_zero]
      calc ∑ i ∈ Finset.range N, c i * s ^ i = ∑ i ∈ Finset.range N, s ^ i * c i :=
            Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ = s ^ l * A := h s hs
        _ = A * s ^ l := mul_comm _ _
    · exact (Set.finite_singleton (0 : ℂ)).infinite_compl
  have hc : ∀ n, (if n ∈ Finset.range N then c n else 0) - (if n = l then A else 0) = 0 := by
    intro n
    have := congrArg (fun q => Polynomial.coeff q n) hp0
    simp only [Polynomial.coeff_sub, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at this
    rw [Finset.sum_ite_eq] at this
    exact this
  refine ⟨fun i hi => ?_, fun hl => ?_⟩
  · have := hc i
    rw [if_pos hi] at this
    exact sub_eq_zero.1 this
  · have := hc l
    rw [if_neg hl, if_pos rfl, zero_sub, neg_eq_zero] at this
    exact this

theorem linear_recurrence_eq_zero_of_sum_lem_2 {N j : ℕ} {f : T.R} {g : ℕ → T.R} (hf : T.PolynomialRingsNs64 j f) (hg : ∀ i, T.PolynomialRingsNs64 i (g i))
    (h : f = ∑ i ∈ Finset.range N, g i) :
    (∀ i ∈ Finset.range N, g i = if i = j then f else 0) ∧ (j ∉ Finset.range N → f = 0) := by
  have key : ∀ x, (∀ i ∈ Finset.range N, T.ev x (g i) = if i = j then T.ev x f else 0) ∧
      (j ∉ Finset.range N → T.ev x f = 0) := by
    intro x
    apply linear_recurrence_eq_zero_of_sum_lem_6 N j (fun i => T.ev x (g i)) (T.ev x f)
    intro s hs
    have e := linear_recurrence_iff_lem_92.1 hf (Units.mk0 s hs) x
    rw [Units.val_mk0] at e
    calc ∑ i ∈ Finset.range N, s ^ i * T.ev x (g i)
        = ∑ i ∈ Finset.range N, T.ev (Units.mk0 s hs • x) (g i) := Finset.sum_congr rfl fun i _ => by
          rw [linear_recurrence_iff_lem_92.1 (hg i) (Units.mk0 s hs) x, Units.val_mk0]
      _ = T.ev (Units.mk0 s hs • x) f := by rw [h, map_sum]
      _ = s ^ j * T.ev x f := e
  refine ⟨fun i hi => ?_, fun hj => linear_recurrence_eq_zero_lem_72 fun x => (key x).2 hj⟩
  by_cases hij : i = j
  · rw [if_pos hij]
    apply sub_eq_zero.1
    apply linear_recurrence_eq_zero_lem_72; intro x
    rw [map_sub, (key x).1 i hi, if_pos hij, sub_self]
  · rw [if_neg hij]
    apply linear_recurrence_eq_zero_lem_72; intro x
    rw [(key x).1 i hi, if_neg hij]

theorem linear_recurrence_eq_lem_34 {j l : ℕ} {a g : T.R} (hg0 : g ≠ 0) (hg : T.PolynomialRingsNs64 j g) (h_le_hyp_8424 : T.PolynomialRingsNs64 (l + j) (a * g)) : T.PolynomialRingsNs64 l a := by
  obtain ⟨N, c, hc, ha⟩ := T.matrixLinearDef_1292 a
  have witt_subspace_eq_zero_lem_174 : ∀ i ∈ Finset.range N, i ≠ l → c i = 0 := by
    intro i hi artin_galois_eq_lem_4524
    have hm : c i * g = 0 := by
      apply linear_recurrence_eq_zero_lem_72; intro x
      rw [map_mul]
      by_cases hgx : T.ev x g = 0
      · rw [hgx, mul_zero]
      · have hp := (linear_recurrence_eq_zero_of_sum_lem_6 N l (fun i => T.ev x (c i)) (T.ev x a) ?_).1 i hi
        · have hp' : T.ev x (c i) = if i = l then T.ev x a else 0 := hp
          rw [hp', if_neg artin_galois_eq_lem_4524, zero_mul]
        · intro s hs
          have e1 := linear_recurrence_iff_lem_92.1 h_le_hyp_8424 (Units.mk0 s hs) x
          have e2 := linear_recurrence_iff_lem_92.1 hg (Units.mk0 s hs) x
          rw [Units.val_mk0] at e1 e2
          have matrix_linear_eq_lem_9940 : T.ev (Units.mk0 s hs • x) a = s ^ l * T.ev x a := by
            rw [map_mul, e2, map_mul, pow_add] at e1
            have hsj : s ^ j * T.ev x g ≠ 0 := mul_ne_zero (pow_ne_zero _ hs) hgx
            apply mul_right_cancel₀ hsj
            rw [e1]; ring
          calc ∑ i ∈ Finset.range N, s ^ i * T.ev x (c i)
              = ∑ i ∈ Finset.range N, T.ev (Units.mk0 s hs • x) (c i) := Finset.sum_congr rfl fun i _ => by
                rw [linear_recurrence_iff_lem_92.1 (hc i) (Units.mk0 s hs) x, Units.val_mk0]
            _ = T.ev (Units.mk0 s hs • x) a := by rw [← map_sum, ← ha]
            _ = s ^ l * T.ev x a := matrix_linear_eq_lem_9940
    exact (mul_eq_zero.1 hm).resolve_right hg0
  by_cases hl : l ∈ Finset.range N
  · rw [ha, Finset.sum_eq_single_of_mem l hl (fun i hi artin_galois_eq_lem_4524 => witt_subspace_eq_zero_lem_174 i hi artin_galois_eq_lem_4524)]
    exact hc l
  · rw [ha, Finset.sum_eq_zero (fun i hi => witt_subspace_eq_zero_lem_174 i hi (fun h => hl (h ▸ hi)))]
    exact linear_recurrence_eq_lem_466 l

theorem linear_recurrence_mem_lem_12 {A : Subgroup T.G} {f g : T.R} (hf : f ∈ T.polynomial_rings_exists_lem A) (hg : g ∈ T.polynomial_rings_exists_lem A) : f * g ∈ T.polynomial_rings_exists_lem A :=
  fun γ hγ => by rw [map_mul, hf γ hγ, hg γ hγ]
theorem linear_recurrence_mem_lem_150 {A : Subgroup T.G} {f g : T.R} (hf : f ∈ T.polynomial_rings_exists_lem A) (hg : g ∈ T.polynomial_rings_exists_lem A) : f + g ∈ T.polynomial_rings_exists_lem A :=
  fun γ hγ => by rw [map_add, hf γ hγ, hg γ hγ]
theorem linear_recurrence_mem_lem_30 {A : Subgroup T.G} {f : T.R} (hf : f ∈ T.polynomial_rings_exists_lem A) : -f ∈ T.polynomial_rings_exists_lem A :=
  fun γ hγ => by rw [map_neg, hf γ hγ]
theorem linear_recurrence_mem_lem_78 {A : Subgroup T.G} : (1 : T.R) ∈ T.polynomial_rings_exists_lem A := fun γ _ => map_one _
theorem linear_recurrence_mem_lem_130 {A : Subgroup T.G} : (0 : T.R) ∈ T.polynomial_rings_exists_lem A := fun γ _ => map_zero _
theorem linear_recurrence_mem_lem_144 {A : Subgroup T.G} {f : T.R} (hf : f ∈ T.polynomial_rings_exists_lem A) (n : ℕ) : f ^ n ∈ T.polynomial_rings_exists_lem A :=
  fun γ hγ => by rw [map_pow, hf γ hγ]
theorem linear_recurrence_mem_lem_26 (f : T.R) : f ∈ T.polynomial_rings_exists_lem ⊥ := fun γ hγ => by
  rw [Subgroup.mem_bot.1 hγ, map_one, AlgEquiv.one_apply]

variable {A : Subgroup T.G} {x : T.X}

theorem linear_recurrence_eq_lem_312 {a : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x a c') : c = c' := by
  obtain ⟨j, f, -, g, -, -, -, hg, ha, hc⟩ := h
  obtain ⟨j', f', -, g', -, -, -, hg', ha', hc'⟩ := h'
  have e : f * g' = f' * g := IsFractionRing.injective T.R T.Ω (by rw [map_mul, map_mul, ← ha, ← ha']; ring)
  have e2 := congrArg (T.ev x) e
  rw [map_mul, map_mul, ← hc, ← hc'] at e2
  have : (c - c') * (T.ev x g * T.ev x g') = 0 := by linear_combination e2
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h (mul_ne_zero hg hg')

theorem linear_recurrence_eq_lem_560 {a b : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x b c') : Val A x (a + b) (c + c') := by
  obtain ⟨j, f, hf, g, hg, artin_galois_eq_lem_6832, matrix_linear_eq_lem_5466, hx, ha, hc⟩ := h
  obtain ⟨j', f', hf', g', hg', h_diff_hyp_66, h_le_hyp_3794, hx', ha', hc'⟩ := h'
  refine ⟨j + j', f * g' + f' * g, linear_recurrence_mem_lem_150 (linear_recurrence_mem_lem_12 hf hg') (linear_recurrence_mem_lem_12 hf' hg), g * g', linear_recurrence_mem_lem_12 hg hg',
    linear_recurrence_eq_lem_256 (linear_recurrence_eq_lem_306 artin_galois_eq_lem_6832 h_le_hyp_3794) (by rw [add_comm]; exact linear_recurrence_eq_lem_306 h_diff_hyp_66 matrix_linear_eq_lem_5466), linear_recurrence_eq_lem_306 matrix_linear_eq_lem_5466 h_le_hyp_3794,
    by rw [map_mul]; exact mul_ne_zero hx hx', ?_, ?_⟩
  · simp only [map_add, map_mul]; rw [← ha, ← ha']; ring
  · simp only [map_add, map_mul]; rw [← hc, ← hc']; ring

theorem linear_recurrence_eq_lem_820 {a b : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x b c') : Val A x (a * b) (c * c') := by
  obtain ⟨j, f, hf, g, hg, artin_galois_eq_lem_6832, matrix_linear_eq_lem_5466, hx, ha, hc⟩ := h
  obtain ⟨j', f', hf', g', hg', h_diff_hyp_66, h_le_hyp_3794, hx', ha', hc'⟩ := h'
  refine ⟨j + j', f * f', linear_recurrence_mem_lem_12 hf hf', g * g', linear_recurrence_mem_lem_12 hg hg', linear_recurrence_eq_lem_306 artin_galois_eq_lem_6832 h_diff_hyp_66, linear_recurrence_eq_lem_306 matrix_linear_eq_lem_5466 h_le_hyp_3794,
    by rw [map_mul]; exact mul_ne_zero hx hx', ?_, ?_⟩
  · simp only [map_mul]; rw [← ha, ← ha']; ring
  · simp only [map_mul]; rw [← hc, ← hc']; ring

theorem linear_recurrence_eq_lem_144 {a : T.F} {c : ℂ} (h : Val A x a c) : Val A x (-a) (-c) := by
  obtain ⟨j, f, hf, g, hg, artin_galois_eq_lem_6832, matrix_linear_eq_lem_5466, hx, ha, hc⟩ := h
  refine ⟨j, -f, linear_recurrence_mem_lem_30 hf, g, hg, linear_recurrence_eq_lem_398 artin_galois_eq_lem_6832, matrix_linear_eq_lem_5466, hx, ?_, ?_⟩
  · simp only [map_neg]; rw [← ha]; ring
  · simp only [map_neg]; rw [← hc]; ring

theorem linear_recurrence_eq_lem_988 : Val A x (0 : T.F) 0 :=
  ⟨0, 0, linear_recurrence_mem_lem_130, 1, linear_recurrence_mem_lem_78, linear_recurrence_eq_lem_466 0, linear_recurrence_eq_lem_684, by simp, by simp, by simp⟩

theorem linear_recurrence_ne_zero_lem_6 : Val A x (1 : T.F) 1 :=
  ⟨0, 1, linear_recurrence_mem_lem_78, 1, linear_recurrence_mem_lem_78, linear_recurrence_eq_lem_684, linear_recurrence_eq_lem_684, by simp, by simp, by simp⟩

theorem linear_recurrence_eq_lem_224 {a : T.F} {c : ℂ} (h : Val A x a c) (hc0 : c ≠ 0) : Val A x a⁻¹ c⁻¹ := by
  obtain ⟨j, f, hf, g, hg, artin_galois_eq_lem_6832, matrix_linear_eq_lem_5466, hx, ha, hc⟩ := h
  have hfx : T.ev x f ≠ 0 := by rw [← hc]; exact mul_ne_zero hc0 hx
  have core_arithmetic_eq_zero_lem_46 : T.ι f ≠ 0 := by
    intro h0; apply hfx
    rw [(IsFractionRing.injective T.R T.Ω (h0.trans (map_zero _).symm)), map_zero]
  have hφ : T.φ a ≠ 0 := by intro h0; apply core_arithmetic_eq_zero_lem_46; rw [← ha, h0, zero_mul]
  refine ⟨j, g, hg, f, hf, matrix_linear_eq_lem_5466, artin_galois_eq_lem_6832, hfx, ?_, ?_⟩
  · rw [map_inv₀, ← ha]; field_simp
  · rw [← hc]; field_simp

end h_step_hyp_56384

def linearRecurrenceDef_26 (T : CombinatoricsGraphNs618) (A : Subgroup T.G) (x : T.X) : Subring T.F where
  carrier := {a | ∃ c, Val A x a c}
  mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, linear_recurrence_eq_lem_820 h h'⟩
  one_mem' := ⟨1, linear_recurrence_ne_zero_lem_6⟩
  add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, linear_recurrence_eq_lem_560 h h'⟩
  zero_mem' := ⟨0, linear_recurrence_eq_lem_988⟩
  neg_mem' := fun ⟨_, h⟩ => ⟨_, linear_recurrence_eq_lem_144 h⟩

theorem linear_recurrence_iff_lem_18 {T : CombinatoricsGraphNs618} {A : Subgroup T.G} {x : T.X} {a : T.F} : a ∈ linearRecurrenceDef_26 T A x ↔ ∃ c, Val A x a c := Iff.rfl

def linearRecurrenceDef_20 (T : CombinatoricsGraphNs618) (A : Subgroup T.G) (x : T.X) : linearRecurrenceDef_26 T A x →+* ℂ where
  toFun a := Classical.choose a.2
  map_one' := linear_recurrence_eq_lem_312 (Classical.choose_spec (linearRecurrenceDef_26 T A x).one_mem) linear_recurrence_ne_zero_lem_6
  map_mul' a b := linear_recurrence_eq_lem_312 (Classical.choose_spec (a * b).2) (linear_recurrence_eq_lem_820 (Classical.choose_spec a.2) (Classical.choose_spec b.2))
  map_zero' := linear_recurrence_eq_lem_312 (Classical.choose_spec (linearRecurrenceDef_26 T A x).zero_mem) linear_recurrence_eq_lem_988
  map_add' a b := linear_recurrence_eq_lem_312 (Classical.choose_spec (a + b).2) (linear_recurrence_eq_lem_560 (Classical.choose_spec a.2) (Classical.choose_spec b.2))

theorem linear_recurrence_iff_lem_104 {T : CombinatoricsGraphNs618} {A : Subgroup T.G} {x : T.X} (a : linearRecurrenceDef_26 T A x) : Val A x a.1 (linearRecurrenceDef_20 T A x a) :=
  Classical.choose_spec a.2

theorem linear_recurrence_ne_zero_lem_10 (T : CombinatoricsGraphNs618) (A : Subgroup T.G) (x : T.X) : ∃ (L : Subring T.F) (ε : L →+* ℂ),
    (∀ a c, Val A x a c ↔ ∃ h : a ∈ L, ε ⟨a, h⟩ = c) ∧ ∀ a : L, ε a ≠ 0 → a.1⁻¹ ∈ L := by
  refine ⟨linearRecurrenceDef_26 T A x, linearRecurrenceDef_20 T A x, fun a c => ⟨fun h => ⟨⟨c, h⟩, linear_recurrence_eq_lem_312 (linear_recurrence_iff_lem_104 ⟨a, ⟨c, h⟩⟩) h⟩, ?_⟩, ?_⟩
  · rintro ⟨ha, rfl⟩; exact linear_recurrence_iff_lem_104 ⟨a, ha⟩
  · intro a ha; exact ⟨_, linear_recurrence_eq_lem_224 (linear_recurrence_iff_lem_104 a) ha⟩

def IsLinearRecurrenceMemPred16 {S : Type} [Ring S] (T : CombinatoricsGraphNs618) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) : T.F :=
  Classical.choose (RingHom.mem_range.1 (h s))

theorem linear_recurrence_eq_lem_986 {S : Type} [Ring S] (T : CombinatoricsGraphNs618) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) :
    T.φ (IsLinearRecurrenceMemPred16 T Ψ h s) = Ψ s := Classical.choose_spec (RingHom.mem_range.1 (h s))

def linearRecurrenceDef_78 {S : Type} [Ring S] (T : CombinatoricsGraphNs618) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) : S →+* T.F where
  toFun := IsLinearRecurrenceMemPred16 T Ψ h
  map_one' := T.φ.injective (by rw [linear_recurrence_eq_lem_986, map_one, map_one])
  map_mul' a b := T.φ.injective (by rw [linear_recurrence_eq_lem_986, map_mul, map_mul, linear_recurrence_eq_lem_986, linear_recurrence_eq_lem_986])
  map_zero' := T.φ.injective (by rw [linear_recurrence_eq_lem_986, map_zero, map_zero])
  map_add' a b := T.φ.injective (by rw [linear_recurrence_eq_lem_986, map_add, map_add, linear_recurrence_eq_lem_986, linear_recurrence_eq_lem_986])

theorem linear_recurrence_eq_lem_726 {S : Type} [Ring S] (T : CombinatoricsGraphNs618) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) :
    T.φ (linearRecurrenceDef_78 T Ψ h s) = Ψ s := linear_recurrence_eq_lem_986 T Ψ h s

section h_step_hyp_47402
variable {T : CombinatoricsGraphNs618}

def linearRecurrenceDef_42 (T : CombinatoricsGraphNs618) (g : T.G) : T.Ω ≃+* T.Ω := T.ext (T.ρ g).toRingEquiv

theorem linear_recurrence_eq_lem_370 (g : T.G) (r : T.R) : linearRecurrenceDef_42 T g (T.ι r) = T.ι (T.ρ g r) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ r

theorem linear_recurrence_eq_lem_874 (g : T.G) (r : T.R) : T.ρ g (T.ρ g⁻¹ r) = r := by
  rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]

theorem linear_recurrence_eq_lem_936 (g : T.G) (y : T.Ω) : linearRecurrenceDef_42 T g (linearRecurrenceDef_42 T g⁻¹ y) = y := by
  have : ((linearRecurrenceDef_42 T g).toRingHom.comp (linearRecurrenceDef_42 T g⁻¹).toRingHom) = RingHom.id T.Ω := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors T.R)
    ext r
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingHom.id_apply]
    rw [linear_recurrence_eq_lem_370, linear_recurrence_eq_lem_370, linear_recurrence_eq_lem_874]
  exact congrArg (fun ψ => ψ y) this

theorem linear_recurrence_eq_lem_808 (g : T.G) (f : T.R) (x : T.X) : T.ev x (T.ρ g f) = T.ev (g⁻¹ • x) f := by
  have := T.matrix_linear_eq_lem_3452 g f (g⁻¹ • x)
  rwa [smul_inv_smul] at this

theorem linear_recurrence_mem_lem_50 {j : ℕ} {f : T.R} (g : T.G) (hf : T.PolynomialRingsNs64 j f) : T.PolynomialRingsNs64 j (T.ρ g f) :=
  linear_recurrence_iff_lem_92.2 fun s x => by rw [linear_recurrence_eq_lem_808, linear_recurrence_eq_lem_808, T.polynomialRingsDef_124, linear_recurrence_iff_lem_92.1 hf]

theorem linear_recurrence_mem_lem_42 (g : T.G) (a : T.F) : linearRecurrenceDef_42 T g (T.φ a) ∈ T.φ.range := by
  obtain ⟨j, f, h, hf, hh, ha⟩ := (T.matrix_linear_iff_lem_150 (T.φ a)).1 (RingHom.mem_range_self _ _)
  refine (T.matrix_linear_iff_lem_150 _).2 ⟨j, T.ρ g f, T.ρ g h, linear_recurrence_mem_lem_50 g hf, linear_recurrence_mem_lem_50 g hh, ?_⟩
  rw [ha, map_div₀, linear_recurrence_eq_lem_370, linear_recurrence_eq_lem_370]

def linearRecurrenceDef_92 (T : CombinatoricsGraphNs618) (g : T.G) : T.F →+* T.F :=
  linearRecurrenceDef_78 T ((linearRecurrenceDef_42 T g).toRingHom.comp T.φ) (fun a => linear_recurrence_mem_lem_42 g a)

theorem linear_recurrence_iff_lem_30 (g : T.G) (a : T.F) : T.φ (linearRecurrenceDef_92 T g a) = linearRecurrenceDef_42 T g (T.φ a) :=
  linear_recurrence_eq_lem_726 T _ _ a

theorem linear_recurrence_iff_lem_6 (T : CombinatoricsGraphNs618) : ∀ g : T.G, ∃ π, PolynomialRingsNs1260 g π ∧ ∀ x a c, Val ⊥ x (π a) c ↔ Val ⊥ (g • x) a c := by
  intro g
  refine ⟨linearRecurrenceDef_92 T g⁻¹, fun a => linear_recurrence_iff_lem_30 g⁻¹ a, fun x a c => ⟨?_, ?_⟩⟩
  · rintro ⟨j, f, -, h, -, artin_galois_eq_lem_6832, h_step_hyp_60666, hx, ha, hc⟩
    refine ⟨j, T.ρ g f, linear_recurrence_mem_lem_26 _, T.ρ g h, linear_recurrence_mem_lem_26 _, linear_recurrence_mem_lem_50 g artin_galois_eq_lem_6832, linear_recurrence_mem_lem_50 g h_step_hyp_60666,
      by rwa [T.matrix_linear_eq_lem_3452], ?_, by rw [T.matrix_linear_eq_lem_3452, T.matrix_linear_eq_lem_3452]; exact hc⟩
    rw [linear_recurrence_iff_lem_30] at ha
    have := congrArg (linearRecurrenceDef_42 T g) ha
    rwa [map_mul, linear_recurrence_eq_lem_936, linear_recurrence_eq_lem_370, linear_recurrence_eq_lem_370] at this
  · rintro ⟨j, f, -, h, -, artin_galois_eq_lem_6832, h_step_hyp_60666, hx, ha, hc⟩
    refine ⟨j, T.ρ g⁻¹ f, linear_recurrence_mem_lem_26 _, T.ρ g⁻¹ h, linear_recurrence_mem_lem_26 _, linear_recurrence_mem_lem_50 g⁻¹ artin_galois_eq_lem_6832, linear_recurrence_mem_lem_50 g⁻¹ h_step_hyp_60666,
      by rwa [linear_recurrence_eq_lem_808, inv_inv], ?_, by rw [linear_recurrence_eq_lem_808, linear_recurrence_eq_lem_808, inv_inv]; exact hc⟩
    rw [linear_recurrence_iff_lem_30, ← linear_recurrence_eq_lem_370, ← linear_recurrence_eq_lem_370, ← map_mul, ha]

theorem linear_recurrence_ne_zero_lem_34 {f : T.R} {x : T.X} (h : T.ev x f ≠ 0) : T.ι f ≠ 0 := by
  intro h0; apply h
  rw [IsFractionRing.injective T.R T.Ω (h0.trans (map_zero _).symm), map_zero]

theorem linear_recurrence_mem_lem_22 (m : T.MatrixLinearNs1644) (i0 l : m.κ) : T.ι (m.z l) / T.ι (m.z i0) ∈ T.φ.range :=
  (T.matrix_linear_iff_lem_150 _).2 ⟨1, m.z l, m.z i0, m.matrix_linear_mem_lem_1776 l, m.matrix_linear_mem_lem_1776 i0, rfl⟩

def linearRecurrenceDef_148 (m : T.MatrixLinearNs1644) (i0 l : m.κ) : T.F := Classical.choose (RingHom.mem_range.1 (linear_recurrence_mem_lem_22 m i0 l))

theorem sum_mem_lem_242 (m : T.MatrixLinearNs1644) (i0 l : m.κ) : T.φ (linearRecurrenceDef_148 m i0 l) = T.ι (m.z l) / T.ι (m.z i0) :=
  Classical.choose_spec (RingHom.mem_range.1 (linear_recurrence_mem_lem_22 m i0 l))

theorem sum_mem_lem_568 {ι : Type} (s : Finset ι) (D : ι → Derivation ℤ T.F T.F) (a : T.F) :
    (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, ih]

theorem sum_eq_lem_2172 (D : Derivation ℤ T.F T.F) (y : T.F) : D y = ∑ a, T.d.repr D a * T.d a y := by
  conv_lhs => rw [← T.d.sum_repr D]
  rw [sum_mem_lem_568]
  simp only [Derivation.smul_apply, smul_eq_mul]

theorem sum_eq_lem_802 {n : ℕ} (hn : n = T.n) (t : Fin n → T.F) (d : Fin n → Derivation ℤ T.F T.F)
    (ht : ∀ i b, d i (t b) = if i = b then 1 else 0) (D : Derivation ℤ T.F T.F) (a : T.F) :
    D a = ∑ j, D (t j) * d j a := by
  subst hn
  have hNM : (Matrix.of fun i a => T.d.repr (d i) a) * (Matrix.of fun a b => T.d a (t b)) = 1 := by
    ext i b
    rw [Matrix.mul_apply, Matrix.one_apply, ← ht i b, sum_eq_lem_2172 (d i) (t b)]
    rfl
  have hMN := mul_eq_one_comm.1 hNM
  have key : ∀ a'', ∑ j, (∑ a', T.d.repr D a' * T.d a' (t j)) * T.d.repr (d j) a'' = T.d.repr D a'' := by
    intro a''
    have := congrFun (show Matrix.vecMul (Matrix.vecMul (fun a => T.d.repr D a) (Matrix.of fun a b => T.d a (t b)))
        (Matrix.of fun i a => T.d.repr (d i) a) = fun a => T.d.repr D a by
      rw [Matrix.vecMul_vecMul, hMN, Matrix.vecMul_one]) a''
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply] at this
    exact this
  symm
  calc ∑ j, D (t j) * d j a
      = ∑ j, ∑ a'', (∑ a', T.d.repr D a' * T.d a' (t j)) * T.d.repr (d j) a'' * T.d a'' a := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [sum_eq_lem_2172 D (t j), sum_eq_lem_2172 (d j) a, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a'', (∑ j, (∑ a', T.d.repr D a' * T.d a' (t j)) * T.d.repr (d j) a'') * T.d a'' a := by
        rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    _ = ∑ a'', T.d.repr D a'' * T.d a'' a := Finset.sum_congr rfl fun a'' _ => by rw [key]
    _ = D a := (sum_eq_lem_2172 D a).symm

theorem linear_recurrence_eq_lem_502 (m : T.MatrixLinearNs1644) (x : T.X) : ∃ c : MatrixLinearNs1998 m T.n, c.ArtinGaloisNs846 x := by
  obtain ⟨I, hI, -⟩ := m.core_arithmetic_eq_lem_19028 x
  let t : Fin T.n → T.F := fun b => linearRecurrenceDef_148 m (I 0) (I b.succ)
  have hM : (Matrix.of fun a b => T.d a (t b)).det ≠ 0 := by
    intro h0
    have hj := m.jac I t (fun b => sum_mem_lem_242 m (I 0) (I b.succ))
    rw [CombinatoricsGraphNs618.convex_measure_eq_lem_7024, h0, zero_pow T.kpos.ne', mul_zero, map_zero, mul_zero, mul_zero] at hj
    apply hI
    rw [map_mul, IsFractionRing.injective T.R T.Ω (hj.trans (map_zero _).symm), map_zero, mul_zero]
  let d : Fin T.n → Derivation ℤ T.F T.F := fun i => ∑ a, (Matrix.of fun a b => T.d a (t b))⁻¹ i a • T.d a
  refine ⟨⟨I, rfl, t, d, fun b => ⟨sum_mem_lem_242 m (I 0) (I b.succ), fun i => ?_⟩⟩, hI⟩
  show (∑ a, (Matrix.of fun a b => T.d a (t b))⁻¹ i a • T.d a) (t b) = _
  rw [sum_mem_lem_568]
  simp only [Derivation.smul_apply, smul_eq_mul]
  have := congrFun (congrFun (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hM)) i) b
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  simpa only [Matrix.of_apply] using this

theorem linear_recurrence_eq_zero_lem_78 {K : Type} [Field K] (ψ : AlgebraicNumbers →+* K) (D : Derivation ℤ K K) (q : AlgebraicNumbers) : D (ψ q) = 0 := by
  have : CharZero K := charZero_of_injective_ringHom ψ.injective
  have h_le_hyp_5952 : ∀ r : ℚ, D (r : K) = 0 := by
    intro r
    have hn : D (r.num : K) = 0 := by
      have := D.map_algebraMap r.num
      rwa [eq_intCast] at this
    have hd : D (r.den : K) = 0 := D.map_natCast r.den
    rw [Rat.cast_def, Derivation.leibniz_div, hn, hd, smul_zero, smul_zero, sub_zero, smul_zero]
  let D' : Derivation ℚ K K := Derivation.mk'
    { toFun := D, map_add' := D.map_add, map_smul' := fun r a => by
        rw [Rat.smul_def, Derivation.leibniz, h_le_hyp_5952, smul_zero, add_zero, RingHom.id_apply, Rat.smul_def, smul_eq_mul] }
    (fun a b => D.leibniz a b)
  have hq : IsIntegral ℚ q := (Algebra.IsAlgebraic.isAlgebraic q).isIntegral
  have hsep : (minpoly ℚ q).Separable := (minpoly.irreducible hq).separable
  have hp0 := minpoly.aeval ℚ q
  have hp' := hsep.aeval_derivative_ne_zero hp0
  have h1 : Polynomial.aeval (ψ q) (minpoly ℚ q) = 0 := by
    rw [show ψ q = ψ.toRatAlgHom q from rfl, Polynomial.aeval_algHom_apply, hp0, map_zero]
  have h2 : Polynomial.aeval (ψ q) (Polynomial.derivative (minpoly ℚ q)) ≠ 0 := by
    rw [show ψ q = ψ.toRatAlgHom q from rfl, Polynomial.aeval_algHom_apply]
    exact fun h => hp' (ψ.toRatAlgHom.toRingHom.injective (h.trans (map_zero _).symm))
  have h3 := D'.map_aeval (minpoly ℚ q) (ψ q)
  rw [h1, map_zero, smul_eq_mul] at h3
  exact (mul_eq_zero.1 h3.symm).resolve_left h2

theorem linear_recurrence_mem_lem_46 (m : T.MatrixLinearNs1644) {γ : T.G} (hγ : γ ∈ m.Γ) (l : m.κ) : T.ρ γ (m.z l) = m.z l :=
  (m.full _).2 (Algebra.subset_adjoin ⟨l, rfl⟩) γ hγ

theorem linear_recurrence_eq_lem_98 (m : T.MatrixLinearNs1644) {γ : T.G} (hγ : γ ∈ m.Γ) (i0 l : m.κ) : linearRecurrenceDef_92 T γ (linearRecurrenceDef_148 m i0 l) = linearRecurrenceDef_148 m i0 l :=
  T.φ.injective (by rw [linear_recurrence_iff_lem_30, sum_mem_lem_242, map_div₀, linear_recurrence_eq_lem_370, linear_recurrence_eq_lem_370, linear_recurrence_mem_lem_46 m hγ, linear_recurrence_mem_lem_46 m hγ])

theorem linear_recurrence_mem_lem_54 (γ : T.G) (a : T.F) : linearRecurrenceDef_92 T γ (linearRecurrenceDef_92 T γ⁻¹ a) = a :=
  T.φ.injective (by rw [linear_recurrence_iff_lem_30, linear_recurrence_iff_lem_30, linear_recurrence_eq_lem_936])

theorem linear_recurrence_eq_lem_802 (m : T.MatrixLinearNs1644) (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F) (d : Fin T.n → Derivation ℤ T.F T.F)
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)))
    (hdt : ∀ i b, d i (t b) = if i = b then 1 else 0) {γ : T.G} (hγ : γ ∈ m.Γ) (i : Fin T.n) (a : T.F)
    (ha : linearRecurrenceDef_92 T γ⁻¹ a = a) : linearRecurrenceDef_92 T γ (d i a) = d i a := by
  have h_eq_hyp_8968 : ∀ b, linearRecurrenceDef_92 T γ⁻¹ (t b) = t b := fun b => T.φ.injective (by
    rw [linear_recurrence_iff_lem_30, ht, map_div₀, linear_recurrence_eq_lem_370, linear_recurrence_eq_lem_370, linear_recurrence_mem_lem_46 m (inv_mem hγ), linear_recurrence_mem_lem_46 m (inv_mem hγ)])
  let D' : Derivation ℤ T.F T.F := Derivation.mk'
    { toFun := fun a => linearRecurrenceDef_92 T γ (d i (linearRecurrenceDef_92 T γ⁻¹ a)),
      map_add' := fun a b => by simp only [map_add],
      map_smul' := fun r a => by simp only [map_zsmul, RingHom.id_apply] }
    (fun a b => by
      show linearRecurrenceDef_92 T γ (d i (linearRecurrenceDef_92 T γ⁻¹ (a * b))) = a • linearRecurrenceDef_92 T γ (d i (linearRecurrenceDef_92 T γ⁻¹ b)) + b • linearRecurrenceDef_92 T γ (d i (linearRecurrenceDef_92 T γ⁻¹ a))
      rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, linear_recurrence_mem_lem_54, linear_recurrence_mem_lem_54,
        smul_eq_mul, smul_eq_mul])
  have h_step_hyp_59214 : ∀ b, D' (t b) = if i = b then 1 else 0 := by
    intro b
    show linearRecurrenceDef_92 T γ (d i (linearRecurrenceDef_92 T γ⁻¹ (t b))) = _
    rw [h_eq_hyp_8968, hdt]
    split_ifs <;> simp
  have h := sum_eq_lem_802 rfl t d hdt D' a
  simp only [h_step_hyp_59214, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
  have h2 : D' a = linearRecurrenceDef_92 T γ (d i a) := by show linearRecurrenceDef_92 T γ (d i (linearRecurrenceDef_92 T γ⁻¹ a)) = _; rw [ha]
  rw [← h2, h]

theorem linear_recurrence_exists_lem_44 (m : T.MatrixLinearNs1644) (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F) (d : Fin T.n → Derivation ℤ T.F T.F)
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)))
    (hdt : ∀ i b, d i (t b) = if i = b then 1 else 0) (x : T.X) (hx : T.ev x (m.z (I 0) * m.J I) ≠ 0)
    (i : Fin T.n) (l : m.κ) : ∃ r, r ∈ T.polynomial_rings_exists_lem m.Γ ∧ T.PolynomialRingsNs64 (T.k * (T.n + 1) + 1) r ∧
      T.φ (d i (linearRecurrenceDef_148 m (I 0) l)) * T.ι (m.J I) = T.ι r := by
  set u := linearRecurrenceDef_148 m (I 0) l with hu
  have matrix_eq_zero_lem_168 : T.ev x (m.J I) ≠ 0 := right_ne_zero_of_mul (by rwa [map_mul] at hx)
  have matrix_linear_eq_lem_5150 : ∀ a', T.d a' u = ∑ j, T.d a' (t j) * d j u := fun a' => sum_eq_lem_802 rfl t d hdt (T.d a') u
  have hI0 : (Function.update I i.succ l) 0 = I 0 := Function.update_of_ne (Fin.succ_ne_zero i).symm l I
  have h_eq_zero_hyp_122 : ∀ b, T.φ ((Function.update t i u) b) = T.ι (m.z ((Function.update I i.succ l) b.succ)) / T.ι (m.z ((Function.update I i.succ l) 0)) := by
    intro b; rw [hI0]
    by_cases hb : b = i
    · subst hb; rw [Function.update_self, Function.update_self]; exact sum_mem_lem_242 m (I 0) l
    · rw [Function.update_of_ne hb, Function.update_of_ne (fun h => hb (Fin.succ_injective _ h))]; exact ht b
  have hM' : (Matrix.of fun a b => T.d a ((Function.update t i u) b)) = (Matrix.of fun a b => T.d a (t b)) * Matrix.updateCol 1 i (fun j => d j u) := by
    ext a b
    rw [Matrix.mul_apply, Matrix.of_apply]
    by_cases hb : b = i
    · subst hb; rw [Function.update_self, matrix_linear_eq_lem_5150 a]; simp only [Matrix.updateCol_self, Matrix.of_apply]
    · rw [Function.update_of_ne hb]
      simp only [Matrix.updateCol_ne hb, Matrix.one_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hdet' : (Matrix.of fun a b => T.d a ((Function.update t i u) b)).det = (Matrix.of fun a b => T.d a (t b)).det * d i u := by
    rw [hM', Matrix.det_mul, ← Matrix.cramer_apply, Matrix.cramer_one]; rfl
  have hvol : T.convex_measure_eq_lem_7024 (Function.update t i u) = T.convex_measure_eq_lem_7024 t * (T.φ (d i u)) ^ T.k := by
    rw [CombinatoricsGraphNs618.convex_measure_eq_lem_7024, CombinatoricsGraphNs618.convex_measure_eq_lem_7024, hdet', mul_pow]; simp only [map_mul, map_pow]; ring
  have hJ' : T.ι (m.J (Function.update I i.succ l)) = T.ι (m.J I) * T.φ (d i u) ^ T.k := by
    rw [m.jac (Function.update I i.succ l) (Function.update t i u) h_eq_zero_hyp_122, m.jac I t ht, hvol, hI0]; ring

  have hint : IsIntegral T.R (T.ι (m.J I) * T.φ (d i u)) := by
    refine ⟨Polynomial.X ^ T.k - Polynomial.C (m.J I ^ (T.k - 1) * m.J (Function.update I i.succ l)),
      Polynomial.monic_X_pow_sub_C _ T.kpos.ne', ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, map_mul, map_pow, hJ', mul_pow, sub_eq_zero]
    calc T.ι (m.J I) ^ T.k * T.φ (d i u) ^ T.k = T.ι (m.J I) ^ (T.k - 1 + 1) * T.φ (d i u) ^ T.k := by
          rw [Nat.sub_add_cancel T.kpos]
      _ = _ := by ring
  obtain ⟨abelianHeightsDef_526, hr0⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have h_mem_hyp_3062 : abelianHeightsDef_526 ∈ T.polynomial_rings_exists_lem m.Γ := by
    intro γ hγ
    apply IsFractionRing.injective T.R T.Ω
    rw [← linear_recurrence_eq_lem_370, hr0, map_mul, linear_recurrence_eq_lem_370, m.matrixLinearDef_602 I γ hγ, ← linear_recurrence_iff_lem_30,
      linear_recurrence_eq_lem_802 m I t d ht hdt hγ i u (linear_recurrence_eq_lem_98 m (inv_mem hγ) (I 0) l)]
  have h_eventually_hyp_206 : T.φ (↑T.h * (Matrix.of fun a b => T.d a (t b)).det ^ T.k) ≠ 0 := by
    intro h0; apply matrix_eq_zero_lem_168
    have hj := m.jac I t ht
    rw [CombinatoricsGraphNs618.convex_measure_eq_lem_7024, h0, mul_zero, mul_zero] at hj
    rw [IsFractionRing.injective T.R T.Ω (hj.trans (map_zero _).symm), map_zero]
  obtain ⟨mvpolyPolyDef_950, f1, g1, hf1, hg1, he1⟩ :=
    (T.matrix_linear_iff_lem_150 _).1 (RingHom.mem_range_self T.φ (↑T.h * (Matrix.of fun a b => T.d a (t b)).det ^ T.k))
  have hg10 : g1 ≠ 0 := by rintro rfl; apply h_eventually_hyp_206; rw [he1, map_zero, div_zero]
  have h_ne_zero_hyp_892 : T.ι g1 ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 hg10
  have h_le_hyp_9586 : m.J I * g1 = m.z (I 0) ^ (T.k * (T.n + 1)) * (T.ν * f1) := by
    apply IsFractionRing.injective T.R T.Ω
    have hj := m.jac I t ht
    rw [CombinatoricsGraphNs618.convex_measure_eq_lem_7024, he1] at hj
    rw [map_mul, hj, map_mul, map_pow, map_mul, mul_assoc, mul_assoc, div_mul_cancel₀ _ h_ne_zero_hyp_892]
  have h_step_hyp_44136 : T.PolynomialRingsNs64 (T.k * (T.n + 1) + 1) (m.J I) := by
    apply linear_recurrence_eq_lem_34 hg10 hg1
    rw [h_le_hyp_9586, show T.k * (T.n + 1) + 1 + mvpolyPolyDef_950 = 1 * (T.k * (T.n + 1)) + (1 + mvpolyPolyDef_950) by ring]
    exact linear_recurrence_eq_lem_306 (abs_eq_lem_810 (m.matrix_linear_mem_lem_1776 (I 0)) _) (linear_recurrence_eq_lem_306 T.val_fld_3136.2 hf1)
  have h_step_hyp_35650 : T.PolynomialRingsNs64 (T.k * (T.n + 1) + 1) abelianHeightsDef_526 := by
    obtain ⟨core_arithmetic_eq_lem_9840, f2, g2, hf2, hg2, matrix_linear_eq_lem_6442⟩ := (T.matrix_linear_iff_lem_150 _).1 (RingHom.mem_range_self T.φ (d i u))
    by_cases h_le_hyp_5922 : g2 = 0
    · have h0 : abelianHeightsDef_526 = 0 := by
        apply IsFractionRing.injective T.R T.Ω
        rw [hr0, matrix_linear_eq_lem_6442, h_le_hyp_5922, map_zero, div_zero, mul_zero]
      rw [h0]; exact linear_recurrence_eq_lem_466 _
    · apply linear_recurrence_eq_lem_34 h_le_hyp_5922 hg2
      have h1 : abelianHeightsDef_526 * g2 = m.J I * f2 := by
        apply IsFractionRing.injective T.R T.Ω
        rw [map_mul, map_mul, hr0, matrix_linear_eq_lem_6442, mul_assoc,
          div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 h_le_hyp_5922)]
      rw [h1]; exact linear_recurrence_eq_lem_306 h_step_hyp_44136 hf2
  exact ⟨abelianHeightsDef_526, h_mem_hyp_3062, h_step_hyp_35650, by rw [hr0, mul_comm]⟩

theorem mvpoly_poly_eq_lem_60 {σ R S : Type} [Fintype σ] [CommSemiring R] [CommSemiring S] (f : R →+* S) (v : σ → S) (c : S)
    {Q : MvPolynomial σ R} {i : ℕ} (hQ : Q.IsHomogeneous i) :
    MvPolynomial.eval₂ f (fun l => c * v l) Q = c ^ i * MvPolynomial.eval₂ f v Q := by
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ l, e l = i := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hQ (MvPolynomial.mem_support_iff.1 he)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

theorem mvpoly_poly_eq_lem_1372 (m : T.MatrixLinearNs1644) (x : T.X) (Q : MvPolynomial m.κ AlgebraicNumbers) :
    T.ev x (MvPolynomial.aeval m.z Q) = MvPolynomial.aeval (fun l => T.ev x (m.z l)) Q := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem mvpoly_poly_prop_lem_308 (m : T.MatrixLinearNs1644) {Q : MvPolynomial m.κ AlgebraicNumbers} {i : ℕ} (hQ : Q.IsHomogeneous i) :
    T.PolynomialRingsNs64 i (MvPolynomial.aeval m.z Q) := linear_recurrence_iff_lem_92.2 fun s x => by
  rw [mvpoly_poly_eq_lem_1372, mvpoly_poly_eq_lem_1372]
  have h : (fun l => T.ev (s • x) (m.z l)) = fun l => s.1 * T.ev x (m.z l) :=
    funext fun l => by rw [linear_recurrence_iff_lem_92.1 (m.matrix_linear_mem_lem_1776 l) s x, pow_one]
  rw [h, MvPolynomial.aeval_def, MvPolynomial.aeval_def, mvpoly_poly_eq_lem_60 _ _ _ hQ]

def linearRecurrenceDef_74 (T : CombinatoricsGraphNs618) : AlgebraicNumbers →+* T.F :=
  linearRecurrenceDef_78 T (T.ι.comp (algebraMap AlgebraicNumbers T.R)) (fun q => (T.matrix_linear_iff_lem_150 _).2 ⟨0, algebraMap AlgebraicNumbers T.R q, 1, linear_recurrence_eq_lem_880 q, linear_recurrence_eq_lem_684,
    by rw [RingHom.comp_apply, map_one, div_one]⟩)

theorem mvpoly_poly_eq_lem_2320 (q : AlgebraicNumbers) : T.φ (linearRecurrenceDef_74 T q) = T.ι (algebraMap AlgebraicNumbers T.R q) := linear_recurrence_eq_lem_726 T _ _ q


end h_step_hyp_47402

section h_step_hyp_33610
variable {T : CombinatoricsGraphNs618}

def mvpolyPolySuppDef_42 {σ : Type} (P : MvPolynomial σ AlgebraicNumbers) : Finset AlgebraicNumbers := P.support.image fun s => P.coeff s

theorem coeff_sum_mem_of_mvpoly_poly_lem_42 {σ : Type} (P : MvPolynomial σ AlgebraicNumbers) {s : σ →₀ ℕ} (hs : s ∈ P.support) : P.coeff s ∈ mvpolyPolySuppDef_42 P :=
  Finset.mem_image_of_mem _ hs

theorem sum_prod_mem_lem_138 {ι : Type} (s : Finset ι) (j : ι → ℕ) (g : ι → T.R) (h : ∀ i ∈ s, T.PolynomialRingsNs64 (j i) (g i)) :
    T.PolynomialRingsNs64 (∑ i ∈ s, j i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (linear_recurrence_eq_lem_684 (T := T))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact linear_recurrence_eq_lem_306 (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem mvpoly_poly_eq_lem_1070 (m : T.MatrixLinearNs1644) {j : ℕ} {f : T.R} (hf : f ∈ T.polynomial_rings_exists_lem m.Γ) (artin_galois_eq_lem_6832 : T.PolynomialRingsNs64 j f) :
    ∃ P : MvPolynomial m.κ AlgebraicNumbers, P.IsHomogeneous j ∧ MvPolynomial.aeval m.z P = f := by
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial m.κ AlgebraicNumbers, MvPolynomial.aeval m.z P = f := by
    have h1 : f ∈ (MvPolynomial.aeval (R := AlgebraicNumbers) m.z).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact (m.full f).1 hf
    exact (AlgHom.mem_range _).1 h1
  have hsum : f = ∑ i ∈ Finset.range (P.totalDegree + 1),
      MvPolynomial.aeval m.z (MvPolynomial.homogeneousComponent i P) := by
    rw [← map_sum, MvPolynomial.sum_homogeneousComponent, hP]
  obtain ⟨h1, h2⟩ := linear_recurrence_eq_zero_of_sum_lem_2 artin_galois_eq_lem_6832 (fun i => mvpoly_poly_prop_lem_308 m (MvPolynomial.homogeneousComponent_isHomogeneous i P)) hsum
  refine ⟨MvPolynomial.homogeneousComponent j P, MvPolynomial.homogeneousComponent_isHomogeneous j P, ?_⟩
  by_cases hj : j ∈ Finset.range (P.totalDegree + 1)
  · have := h1 j hj
    rw [if_pos rfl] at this
    exact this
  · rw [h2 hj, MvPolynomial.homogeneousComponent_eq_zero, map_zero]
    simpa [Finset.mem_range, not_lt] using hj

def mvpolyPolyDef_82 (m : T.MatrixLinearNs1644) (i0 : m.κ) : MvPolynomial m.κ AlgebraicNumbers →+* T.F :=
  MvPolynomial.eval₂Hom (linearRecurrenceDef_74 T) (fun l => linearRecurrenceDef_148 m i0 l)

theorem mvpoly_poly_eq_lem_1500 (m : T.MatrixLinearNs1644) (i0 : m.κ) (h0 : T.ι (m.z i0) ≠ 0) {j : ℕ} {P : MvPolynomial m.κ AlgebraicNumbers}
    (hP : P.IsHomogeneous j) : T.φ (mvpolyPolyDef_82 m i0 P) = T.ι (MvPolynomial.aeval m.z P) / T.ι (m.z i0) ^ j := by
  have hc : T.φ.comp (linearRecurrenceDef_74 T) = T.ι.comp (algebraMap AlgebraicNumbers T.R) := RingHom.ext fun q => mvpoly_poly_eq_lem_2320 q
  have hu' : (T.φ ∘ fun l => linearRecurrenceDef_148 m i0 l) = fun l => (T.ι (m.z i0))⁻¹ * (T.ι ∘ m.z) l :=
    funext fun l => by simp only [Function.comp, sum_mem_lem_242, div_eq_inv_mul]
  rw [mvpolyPolyDef_82, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, hc, hu', mvpoly_poly_eq_lem_60 _ _ _ hP,
    MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left T.ι, inv_pow, inv_mul_eq_div]

theorem linear_recurrence_mem_of_mvpoly_poly_lem (m : T.MatrixLinearNs1644) (i0 : m.κ) (cs : Finset AlgebraicNumbers) (B : Subring T.F) (hc : ∀ q ∈ cs, linearRecurrenceDef_74 T q ∈ B)
    (hu : ∀ l, linearRecurrenceDef_148 m i0 l ∈ B) (P : MvPolynomial m.κ AlgebraicNumbers) (hP : ∀ s ∈ P.support, P.coeff s ∈ cs) :
    mvpolyPolyDef_82 m i0 P ∈ B := by
  rw [mvpolyPolyDef_82, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
  exact sum_mem fun s hs => mul_mem (hc _ (hP s hs)) (prod_mem fun l _ => pow_mem (hu l) _)

theorem mvpoly_poly_mem_lem_174 (m : T.MatrixLinearNs1644) (cs : Finset AlgebraicNumbers) (P : MvPolynomial m.κ AlgebraicNumbers) (hP : ∀ s ∈ P.support, P.coeff s ∈ cs) :
    MvPolynomial.aeval m.z P ∈ Subring.closure (algebraMap AlgebraicNumbers T.R '' cs ∪ Set.range m.z) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  exact sum_mem fun s hs => mul_mem (Subring.subset_closure
      (show algebraMap AlgebraicNumbers T.R (P.coeff s) ∈ algebraMap AlgebraicNumbers T.R '' (cs : Set AlgebraicNumbers) ∪ Set.range m.z from Or.inl ⟨_, hP s hs, rfl⟩))
    (prod_mem fun l _ => pow_mem (Subring.subset_closure
      (show m.z l ∈ algebraMap AlgebraicNumbers T.R '' (cs : Set AlgebraicNumbers) ∪ Set.range m.z from Or.inr ⟨l, rfl⟩)) _)

theorem linear_recurrence_prop_lem_192 (m : T.MatrixLinearNs1644) (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F)
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0))) (h_lt_hyp_1466 : m.J I ≠ 0) :
    T.PolynomialRingsNs64 (T.k * (T.n + 1) + 1) (m.J I) := by
  have h_eventually_hyp_206 : T.φ (↑T.h * (Matrix.of fun a b => T.d a (t b)).det ^ T.k) ≠ 0 := by
    intro h0; apply h_lt_hyp_1466
    have hj := m.jac I t ht
    rw [CombinatoricsGraphNs618.convex_measure_eq_lem_7024, h0, mul_zero, mul_zero] at hj
    exact IsFractionRing.injective T.R T.Ω (hj.trans (map_zero _).symm)
  obtain ⟨mvpolyPolyDef_950, f1, g1, hf1, hg1, he1⟩ :=
    (T.matrix_linear_iff_lem_150 _).1 (RingHom.mem_range_self T.φ (↑T.h * (Matrix.of fun a b => T.d a (t b)).det ^ T.k))
  have hg10 : g1 ≠ 0 := by rintro rfl; apply h_eventually_hyp_206; rw [he1, map_zero, div_zero]
  have h_ne_zero_hyp_892 : T.ι g1 ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 hg10
  have h_le_hyp_9586 : m.J I * g1 = m.z (I 0) ^ (T.k * (T.n + 1)) * (T.ν * f1) := by
    apply IsFractionRing.injective T.R T.Ω
    have hj := m.jac I t ht
    rw [CombinatoricsGraphNs618.convex_measure_eq_lem_7024, he1] at hj
    rw [map_mul, hj, map_mul, map_pow, map_mul, mul_assoc, mul_assoc, div_mul_cancel₀ _ h_ne_zero_hyp_892]
  apply linear_recurrence_eq_lem_34 hg10 hg1
  rw [h_le_hyp_9586, show T.k * (T.n + 1) + 1 + mvpolyPolyDef_950 = 1 * (T.k * (T.n + 1)) + (1 + mvpolyPolyDef_950) by ring]
  exact linear_recurrence_eq_lem_306 (abs_eq_lem_810 (m.matrix_linear_mem_lem_1776 (I 0)) _) (linear_recurrence_eq_lem_306 T.val_fld_3136.2 hf1)

end h_step_hyp_33610

theorem linear_recurrence_eq_lem_30 : IsSchemesCurvesExistsPred140 := by
  intro T m n c x S hx hS
  classical
  obtain ⟨I, hn, t, d, ht⟩ := c
  subst hn
  have hx' : T.ev x (m.z (I 0) * m.J I) ≠ 0 := hx
  have core_arithmetic_eq_lem_1284 : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)) := fun b => (ht b).1
  have hdt : ∀ i b, d i (t b) = if i = b then 1 else 0 := fun i b => (ht b).2 i
  have h_step_hyp_21172 : T.ev x (m.z (I 0)) ≠ 0 := left_ne_zero_of_mul (by rwa [map_mul] at hx')
  have hJx : T.ev x (m.J I) ≠ 0 := right_ne_zero_of_mul (by rwa [map_mul] at hx')
  have IsConvexMeasureExistsPred82 : T.ι (m.z (I 0)) ≠ 0 := linear_recurrence_ne_zero_lem_34 h_step_hyp_21172
  have h_step_hyp_32728 : T.ι (m.J I) ≠ 0 := linear_recurrence_ne_zero_lem_34 hJx
  have h_step_hyp_44136 := linear_recurrence_prop_lem_192 m I t core_arithmetic_eq_lem_1284 (fun h => hJx (by rw [h, map_zero]))
  have hS' : ∀ f ∈ S, ∃ (j : ℕ) (F G : T.R), F ∈ T.polynomial_rings_exists_lem m.Γ ∧ G ∈ T.polynomial_rings_exists_lem m.Γ ∧ T.PolynomialRingsNs64 j F ∧ T.PolynomialRingsNs64 j G ∧
      T.ev x G ≠ 0 ∧ T.φ f * T.ι G = T.ι F := by
    intro f hf
    obtain ⟨z, j, F, hF, G, hG, h_eq_hyp_4166, h_le_hyp_6002, h_ne_zero_hyp_1812, he, -⟩ := hS f hf
    exact ⟨j, F, G, hF, hG, h_eq_hyp_4166, h_le_hyp_6002, h_ne_zero_hyp_1812, he⟩
  choose! detDef_26 ArtinGaloisNs530 MatrixLinearNs1836 hFf hGf h_eq_hyp_4166 h_le_hyp_6002 h_ne_zero_hyp_1812 hfe using hS'
  have h_eq_hyp_3130 : ∀ f ∈ S, ∃ P : MvPolynomial m.κ AlgebraicNumbers, P.IsHomogeneous (detDef_26 f) ∧ MvPolynomial.aeval m.z P = ArtinGaloisNs530 f :=
    fun f hf => mvpoly_poly_eq_lem_1070 m (hFf f hf) (h_eq_hyp_4166 f hf)
  choose! MatrixLinearNs1980 h_step_hyp_3122 h_step_hyp_56518 using h_eq_hyp_3130
  have h_le_hyp_1450 : ∀ f ∈ S, ∃ P : MvPolynomial m.κ AlgebraicNumbers, P.IsHomogeneous (detDef_26 f) ∧ MvPolynomial.aeval m.z P = MatrixLinearNs1836 f :=
    fun f hf => mvpoly_poly_eq_lem_1070 m (hGf f hf) (h_le_hyp_6002 f hf)
  choose! PolynomialRingsNs1390 h_step_hyp_41652 hPG using h_le_hyp_1450
  have hr' : ∀ absDef_184 : Fin T.n × m.κ, ∃ r, r ∈ T.polynomial_rings_exists_lem m.Γ ∧ T.PolynomialRingsNs64 (T.k * (T.n + 1) + 1) r ∧
      T.φ (d absDef_184.1 (linearRecurrenceDef_148 m (I 0) absDef_184.2)) * T.ι (m.J I) = T.ι r :=
    fun absDef_184 => linear_recurrence_exists_lem_44 m I t d core_arithmetic_eq_lem_1284 hdt x hx' absDef_184.1 absDef_184.2
  choose rr h_step_hyp_62822 h_step_hyp_50748 h_step_hyp_26660 using hr'
  have h_step_hyp_11866 : ∀ absDef_184 : Fin T.n × m.κ, ∃ P : MvPolynomial m.κ AlgebraicNumbers, P.IsHomogeneous (T.k * (T.n + 1) + 1) ∧
      MvPolynomial.aeval m.z P = rr absDef_184 := fun absDef_184 => mvpoly_poly_eq_lem_1070 m (h_step_hyp_62822 absDef_184) (h_step_hyp_50748 absDef_184)
  choose CoreArithmeticInjNs2 h_step_hyp_19498 h_prod_le_hyp_18 using h_step_hyp_11866
  obtain ⟨ArtinGaloisNs2522, h_step_hyp_13380, hPJ⟩ := mvpoly_poly_eq_lem_1070 m (m.matrixLinearDef_602 I) h_step_hyp_44136
  obtain ⟨⟨c', h_step_hyp_19258, h_lt_hyp_138⟩, -⟩ := (m.matrix_linear_nonempty_lem_12 (fun i => T.ev x (m.z i))).1 ⟨x, rfl⟩
  have h_step_hyp_18768 : MvPolynomial.aeval m.z (MvPolynomial.monomial c' (1 : AlgebraicNumbers)) = m.prod_eq_lem_2 c' := by
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]; rfl
  have h_mvpoly_poly_eq_hyp_8 : (MvPolynomial.monomial c' (1 : AlgebraicNumbers)).IsHomogeneous m.e :=
    MvPolynomial.isHomogeneous_monomial _ (m.deg_lt_fld_2.2 c' h_step_hyp_19258)
  have h_step_hyp_25070 : (MvPolynomial.X (I 0) : MvPolynomial m.κ AlgebraicNumbers).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X _ _
  have hX : MvPolynomial.aeval m.z (MvPolynomial.X (I 0) : MvPolynomial m.κ AlgebraicNumbers) = m.z (I 0) :=
    MvPolynomial.aeval_X _ _
  have h_step_hyp_49706 : T.ev x (m.prod_eq_lem_2 c') ≠ 0 := by
    unfold CombinatoricsGraphNs618.MatrixLinearNs1644.prod_eq_lem_2
    rw [Finsupp.prod, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i hi => by rw [map_pow]; exact pow_ne_zero _ (h_lt_hyp_138 i hi)
  have h_step_hyp_59118 : T.ι (m.prod_eq_lem_2 c') ≠ 0 := linear_recurrence_ne_zero_lem_34 h_step_hyp_49706
  have h_step_hyp_15524 : ∀ f ∈ S, T.ι (MatrixLinearNs1836 f) ≠ 0 := fun f hf => linear_recurrence_ne_zero_lem_34 (h_ne_zero_hyp_1812 f hf)
  let Ps : Finset (MvPolynomial m.κ AlgebraicNumbers) := ((S.image MatrixLinearNs1980 ∪ S.image PolynomialRingsNs1390) ∪ Finset.univ.image CoreArithmeticInjNs2) ∪
    {ArtinGaloisNs2522, MvPolynomial.monomial c' 1, MvPolynomial.X (I 0)}
  let cs : Finset AlgebraicNumbers := Ps.biUnion mvpolyPolySuppDef_42
  have hcs : ∀ P ∈ Ps, ∀ s ∈ P.support, P.coeff s ∈ cs := fun P hP s hs =>
    Finset.mem_biUnion.2 ⟨P, hP, coeff_sum_mem_of_mvpoly_poly_lem_42 P hs⟩
  have h_mem_hyp_4148 : ∀ f ∈ S, MatrixLinearNs1980 f ∈ Ps := fun f hf =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem MatrixLinearNs1980 hf)))
  have h_mem_hyp_832 : ∀ f ∈ S, PolynomialRingsNs1390 f ∈ Ps := fun f hf =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem PolynomialRingsNs1390 hf)))
  have h_mem_hyp_270 : ∀ absDef_184, CoreArithmeticInjNs2 absDef_184 ∈ Ps := fun absDef_184 =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem CoreArithmeticInjNs2 (Finset.mem_univ absDef_184)))
  have h_mem_hyp_3820 : ArtinGaloisNs2522 ∈ Ps := Finset.mem_union_right _ (by simp)
  have h_mvpoly_poly_hyp_152 : MvPolynomial.monomial c' (1 : AlgebraicNumbers) ∈ Ps := Finset.mem_union_right _ (by simp)
  have h_eq_hyp_1748 : (MvPolynomial.X (I 0) : MvPolynomial m.κ AlgebraicNumbers) ∈ Ps := Finset.mem_union_right _ (by simp)
  let u' : T.R := ∏ f ∈ S, MatrixLinearNs1836 f
  let u : T.R := m.z (I 0) * m.J I * m.prod_eq_lem_2 c' * u'
  let e : ℕ := 1 + (T.k * (T.n + 1) + 1) + m.e + ∑ f ∈ S, detDef_26 f
  have h_step_hyp_17494 : T.PolynomialRingsNs64 m.e (m.prod_eq_lem_2 c') := by rw [← h_step_hyp_18768]; exact mvpoly_poly_prop_lem_308 m h_mvpoly_poly_eq_hyp_8
  have hdu : T.PolynomialRingsNs64 e u :=
    linear_recurrence_eq_lem_306 (linear_recurrence_eq_lem_306 (linear_recurrence_eq_lem_306 (m.matrix_linear_mem_lem_1776 _) h_step_hyp_44136) h_step_hyp_17494) (sum_prod_mem_lem_138 S detDef_26 MatrixLinearNs1836 h_le_hyp_6002)
  have h_step_hyp_61118 : T.ev x u ≠ 0 := by
    simp only [u, u', map_mul, map_prod]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h_step_hyp_21172 hJx) h_step_hyp_49706) (Finset.prod_ne_zero_iff.2 fun f hf => h_ne_zero_hyp_1812 f hf)
  have h_step_hyp_24304 : T.ι u ≠ 0 := linear_recurrence_ne_zero_lem_34 h_step_hyp_61118
  have h_step_hyp_60740 : T.ι u = T.ι (m.z (I 0)) * T.ι (m.J I) * T.ι (m.prod_eq_lem_2 c') * ∏ f ∈ S, T.ι (MatrixLinearNs1836 f) := by
    simp only [u, u', map_mul, map_prod]
  let complex_analytic_eq_lem_98 : Set T.Ω := insert (T.ι (m.z (I 0)) ^ e / T.ι u)
    ((fun q => T.ι (algebraMap AlgebraicNumbers T.R q)) '' (cs : Set AlgebraicNumbers) ∪ Set.range fun i => T.ι (m.z i) / T.ι (m.z (I 0)))
  let C : Subring T.Ω := Subring.closure complex_analytic_eq_lem_98
  let A : Subring T.F := C.comap T.φ
  have hgr : complex_analytic_eq_lem_98 ⊆ T.φ.range := by
    intro y hy
    rcases hy with rfl | ⟨q, -, rfl⟩ | ⟨i, rfl⟩
    · exact (T.matrix_linear_iff_lem_150 _).2 ⟨e, _, u, by have h := abs_eq_lem_810 (m.matrix_linear_mem_lem_1776 (I 0)) e; rwa [one_mul] at h, hdu, by rw [map_pow]⟩
    · exact (T.matrix_linear_iff_lem_150 _).2 ⟨0, algebraMap AlgebraicNumbers T.R q, 1, linear_recurrence_eq_lem_880 q, linear_recurrence_eq_lem_684, by rw [map_one, div_one]⟩
    · exact linear_recurrence_mem_lem_22 m (I 0) i
  have h_mem_hyp_258 : C ≤ T.φ.range := (Subring.closure_le).2 hgr
  have hA : A.map T.φ = C := by rw [Subring.map_comap_eq, inf_eq_left.2 h_mem_hyp_258]
  have h_measurable_hyp_14 : ∀ a, a ∈ A ↔ T.φ a ∈ C := fun a => Iff.rfl
  have h_step_hyp_61688 : ∀ q ∈ cs, linearRecurrenceDef_74 T q ∈ A := fun q hq => by
    rw [h_measurable_hyp_14, mvpoly_poly_eq_lem_2320]; exact Subring.subset_closure (Or.inr (Or.inl ⟨q, hq, rfl⟩))
  have h_abs_le_hyp_170 : ∀ l, linearRecurrenceDef_148 m (I 0) l ∈ A := fun l => by
    rw [h_measurable_hyp_14, sum_mem_lem_242]; exact Subring.subset_closure (Or.inr (Or.inr ⟨l, rfl⟩))
  have hfac : ∀ P ∈ Ps, ∀ {j : ℕ} {g : T.R}, P.IsHomogeneous j → MvPolynomial.aeval m.z P = g →
      T.ι g / T.ι (m.z (I 0)) ^ j ∈ C := by
    intro P hP j g hh hg
    rw [← hg, ← mvpoly_poly_eq_lem_1500 m (I 0) IsConvexMeasureExistsPred82 hh]
    exact linear_recurrence_mem_of_mvpoly_poly_lem m (I 0) cs A h_step_hyp_61688 h_abs_le_hyp_170 P (hcs P hP)
  have h_step_hyp_10878 : T.ι (m.z (I 0)) ^ e / T.ι u ∈ C := Subring.subset_closure (Set.mem_insert _ _)
  have h_step_hyp_11460 : T.ι (m.z (I 0)) / T.ι (m.z (I 0)) ^ 1 ∈ C := hfac _ h_eq_hyp_1748 h_step_hyp_25070 hX
  have h_ne_zero_hyp_1870 : T.ι (m.J I) / T.ι (m.z (I 0)) ^ (T.k * (T.n + 1) + 1) ∈ C := hfac _ h_mem_hyp_3820 h_step_hyp_13380 hPJ
  have hMf : T.ι (m.prod_eq_lem_2 c') / T.ι (m.z (I 0)) ^ m.e ∈ C := hfac _ h_mvpoly_poly_hyp_152 h_mvpoly_poly_eq_hyp_8 h_step_hyp_18768
  have h_mem_hyp_1850 : ∀ f ∈ S, T.ι (MatrixLinearNs1836 f) / T.ι (m.z (I 0)) ^ (detDef_26 f) ∈ C := fun f hf =>
    hfac _ (h_mem_hyp_832 f hf) (h_step_hyp_41652 f hf) (hPG f hf)
  have h_mem_hyp_2548 : ∀ f ∈ S, T.ι (ArtinGaloisNs530 f) / T.ι (m.z (I 0)) ^ (detDef_26 f) ∈ C := fun f hf =>
    hfac _ (h_mem_hyp_4148 f hf) (h_step_hyp_3122 f hf) (h_step_hyp_56518 f hf)
  have h_finrank_hyp : ∀ absDef_184, T.ι (rr absDef_184) / T.ι (m.z (I 0)) ^ (T.k * (T.n + 1) + 1) ∈ C := fun absDef_184 =>
    hfac _ (h_mem_hyp_270 absDef_184) (h_step_hyp_19498 absDef_184) (h_prod_le_hyp_18 absDef_184)

  have hSA : ∀ f ∈ S, f ∈ A := by
    intro f hf
    rw [h_measurable_hyp_14]
    have h_ne_zero_hyp_570 : T.φ f = T.ι (ArtinGaloisNs530 f) / T.ι (MatrixLinearNs1836 f) := by rw [eq_div_iff (h_step_hyp_15524 f hf), hfe f hf]
    have mvpoly_poly_tot_deg_le_lem_206 : ∏ f' ∈ S.erase f, (T.ι (MatrixLinearNs1836 f') / T.ι (m.z (I 0)) ^ detDef_26 f') ∈ C :=
      prod_mem fun f' hf' => h_mem_hyp_1850 f' (Finset.mem_of_mem_erase hf')
    have hQ : ∏ f' ∈ S.erase f, T.ι (MatrixLinearNs1836 f') ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun f' hf' => h_step_hyp_15524 f' (Finset.mem_of_mem_erase hf')
    have key : T.φ f = (T.ι (ArtinGaloisNs530 f) / T.ι (m.z (I 0)) ^ detDef_26 f) * (T.ι (m.z (I 0)) ^ e / T.ι u) *
        ((T.ι (m.z (I 0)) / T.ι (m.z (I 0)) ^ 1) * (T.ι (m.J I) / T.ι (m.z (I 0)) ^ (T.k * (T.n + 1) + 1)) *
          (T.ι (m.prod_eq_lem_2 c') / T.ι (m.z (I 0)) ^ m.e) * ∏ f' ∈ S.erase f, (T.ι (MatrixLinearNs1836 f') / T.ι (m.z (I 0)) ^ detDef_26 f')) := by
      rw [h_ne_zero_hyp_570, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, h_step_hyp_60740, ← Finset.mul_prod_erase S _ hf]
      have he_eq : e = 1 + (T.k * (T.n + 1) + 1) + m.e + (detDef_26 f + ∑ f' ∈ S.erase f, detDef_26 f') := by
        simp only [e]; rw [Finset.add_sum_erase S detDef_26 hf]
      rw [he_eq]
      field_simp
      ring
    rw [key]
    exact mul_mem (mul_mem (h_mem_hyp_2548 f hf) h_step_hyp_10878) (mul_mem (mul_mem (mul_mem h_step_hyp_11460 h_ne_zero_hyp_1870) hMf) mvpoly_poly_tot_deg_le_lem_206)
  have h_step_hyp_51624 : ∏ f ∈ S, (T.ι (MatrixLinearNs1836 f) / T.ι (m.z (I 0)) ^ detDef_26 f) ∈ C := prod_mem fun f hf => h_mem_hyp_1850 f hf
  have h_step_hyp_21532 : ∏ f ∈ S, T.ι (MatrixLinearNs1836 f) ≠ 0 := Finset.prod_ne_zero_iff.2 fun f hf => h_step_hyp_15524 f hf
  have h_step_hyp_3954 : ∀ i l, d i (linearRecurrenceDef_148 m (I 0) l) ∈ A := by
    intro i l
    rw [h_measurable_hyp_14]
    have h_diff_hyp_44 : T.φ (d i (linearRecurrenceDef_148 m (I 0) l)) = T.ι (rr (i, l)) / T.ι (m.J I) := by
      rw [eq_div_iff h_step_hyp_32728]; exact h_step_hyp_26660 (i, l)
    have key : T.φ (d i (linearRecurrenceDef_148 m (I 0) l)) =
        (T.ι (rr (i, l)) / T.ι (m.z (I 0)) ^ (T.k * (T.n + 1) + 1)) * (T.ι (m.z (I 0)) ^ e / T.ι u) *
        ((T.ι (m.z (I 0)) / T.ι (m.z (I 0)) ^ 1) * (T.ι (m.prod_eq_lem_2 c') / T.ι (m.z (I 0)) ^ m.e) *
          ∏ f ∈ S, (T.ι (MatrixLinearNs1836 f) / T.ι (m.z (I 0)) ^ detDef_26 f)) := by
      rw [h_diff_hyp_44, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, h_step_hyp_60740]
      simp only [e]
      field_simp
      ring
    rw [key]
    exact mul_mem (mul_mem (h_finrank_hyp (i, l)) h_step_hyp_10878) (mul_mem (mul_mem h_step_hyp_11460 hMf) h_step_hyp_51624)
  obtain ⟨V, hV⟩ := RingHom.mem_range.1 (hgr (Set.mem_insert _ _))
  have h_le_hyp_4984 : V ∈ A := by rw [h_measurable_hyp_14, hV]; exact h_step_hyp_10878
  have h_step_hyp_27698 : T.φ (mvpolyPolyDef_82 m (I 0) (MvPolynomial.X (I 0)) * mvpolyPolyDef_82 m (I 0) ArtinGaloisNs2522 * mvpolyPolyDef_82 m (I 0) (MvPolynomial.monomial c' 1) *
      ∏ f ∈ S, mvpolyPolyDef_82 m (I 0) (PolynomialRingsNs1390 f)) = T.ι u / T.ι (m.z (I 0)) ^ e := by
    have h_prod_mem_hyp_32 : ∏ f ∈ S, T.φ (mvpolyPolyDef_82 m (I 0) (PolynomialRingsNs1390 f)) = ∏ f ∈ S, (T.ι (MatrixLinearNs1836 f) / T.ι (m.z (I 0)) ^ detDef_26 f) :=
      Finset.prod_congr rfl fun f hf => by rw [mvpoly_poly_eq_lem_1500 m (I 0) IsConvexMeasureExistsPred82 (h_step_hyp_41652 f hf), hPG f hf]
    rw [map_mul, map_mul, map_mul, map_prod, h_prod_mem_hyp_32, mvpoly_poly_eq_lem_1500 m (I 0) IsConvexMeasureExistsPred82 h_step_hyp_25070, mvpoly_poly_eq_lem_1500 m (I 0) IsConvexMeasureExistsPred82 h_step_hyp_13380,
      mvpoly_poly_eq_lem_1500 m (I 0) IsConvexMeasureExistsPred82 h_mvpoly_poly_eq_hyp_8, hX, hPJ, h_step_hyp_18768, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, h_step_hyp_60740]
    simp only [e]
    field_simp
    ring
  let B : Subring T.F :=
    { carrier := {a | a ∈ A ∧ ∀ i, d i a ∈ A}
      zero_mem' := ⟨A.zero_mem, fun i => by rw [map_zero]; exact A.zero_mem⟩
      one_mem' := ⟨A.one_mem, fun i => by rw [Derivation.map_one_eq_zero]; exact A.zero_mem⟩
      add_mem' := fun {a b} ha hb => by
        obtain ⟨polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406⟩ := ha
        obtain ⟨hb1, hb2⟩ := hb
        exact ⟨A.add_mem polynomial_rings_lt_lem_106 hb1, fun i => by rw [map_add]; exact A.add_mem (matrix_linear_eq_lem_2406 i) (hb2 i)⟩
      neg_mem' := fun {a} ha => by
        obtain ⟨polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406⟩ := ha
        exact ⟨A.neg_mem polynomial_rings_lt_lem_106, fun i => by rw [map_neg]; exact A.neg_mem (matrix_linear_eq_lem_2406 i)⟩
      mul_mem' := fun {a b} ha hb => by
        obtain ⟨polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406⟩ := ha
        obtain ⟨hb1, hb2⟩ := hb
        exact ⟨A.mul_mem polynomial_rings_lt_lem_106 hb1, fun i => by
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
          exact A.add_mem (A.mul_mem polynomial_rings_lt_lem_106 (hb2 i)) (A.mul_mem hb1 (matrix_linear_eq_lem_2406 i))⟩ }
  have h_mem_hyp_1060 : ∀ a, a ∈ B ↔ a ∈ A ∧ ∀ i, d i a ∈ A := fun a => Iff.rfl
  have h_eq_hyp_5226 : ∀ q ∈ cs, linearRecurrenceDef_74 T q ∈ B := fun q hq =>
    (h_mem_hyp_1060 _).2 ⟨h_step_hyp_61688 q hq, fun i => by rw [linear_recurrence_eq_zero_lem_78]; exact A.zero_mem⟩
  have huB : ∀ l, linearRecurrenceDef_148 m (I 0) l ∈ B := fun l => (h_mem_hyp_1060 _).2 ⟨h_abs_le_hyp_170 l, fun i => h_step_hyp_3954 i l⟩
  have h_step_hyp_15252 : ∀ P ∈ Ps, mvpolyPolyDef_82 m (I 0) P ∈ B := fun P hP => linear_recurrence_mem_of_mvpoly_poly_lem m (I 0) cs B h_eq_hyp_5226 huB P (hcs P hP)
  have h_step_hyp_6948 : mvpolyPolyDef_82 m (I 0) (MvPolynomial.X (I 0)) * mvpolyPolyDef_82 m (I 0) ArtinGaloisNs2522 * mvpolyPolyDef_82 m (I 0) (MvPolynomial.monomial c' 1) *
      ∏ f ∈ S, mvpolyPolyDef_82 m (I 0) (PolynomialRingsNs1390 f) ∈ B :=
    mul_mem (mul_mem (mul_mem (h_step_hyp_15252 _ h_eq_hyp_1748) (h_step_hyp_15252 _ h_mem_hyp_3820)) (h_step_hyp_15252 _ h_mvpoly_poly_hyp_152)) (prod_mem fun f hf => h_step_hyp_15252 _ (h_mem_hyp_832 f hf))
  have hVU : V * (mvpolyPolyDef_82 m (I 0) (MvPolynomial.X (I 0)) * mvpolyPolyDef_82 m (I 0) ArtinGaloisNs2522 * mvpolyPolyDef_82 m (I 0) (MvPolynomial.monomial c' 1) *
      ∏ f ∈ S, mvpolyPolyDef_82 m (I 0) (PolynomialRingsNs1390 f)) = 1 := T.φ.injective (by
    rw [map_mul, hV, h_step_hyp_27698, map_one]
    field_simp)
  have h_step_hyp_14024 : V ∈ B := by
    refine (h_mem_hyp_1060 _).2 ⟨h_le_hyp_4984, fun i => ?_⟩
    have h := congrArg (d i) hVU
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.map_one_eq_zero] at h
    have h2 : d i V = -(V * V) * d i (mvpolyPolyDef_82 m (I 0) (MvPolynomial.X (I 0)) * mvpolyPolyDef_82 m (I 0) ArtinGaloisNs2522 *
        mvpolyPolyDef_82 m (I 0) (MvPolynomial.monomial c' 1) * ∏ f ∈ S, mvpolyPolyDef_82 m (I 0) (PolynomialRingsNs1390 f)) := by
      linear_combination V * h - (d i V) * hVU
    rw [h2]
    exact A.mul_mem (A.neg_mem (A.mul_mem h_le_hyp_4984 h_le_hyp_4984)) (((h_mem_hyp_1060 _).1 h_step_hyp_6948).2 i)
  have hgB : complex_analytic_eq_lem_98 ⊆ (B.map T.φ : Set T.Ω) := by
    intro y hy
    rcases hy with rfl | ⟨q, hq, rfl⟩ | ⟨l, rfl⟩
    · exact Subring.mem_map.2 ⟨V, h_step_hyp_14024, hV⟩
    · exact Subring.mem_map.2 ⟨linearRecurrenceDef_74 T q, h_eq_hyp_5226 q hq, mvpoly_poly_eq_lem_2320 q⟩
    · exact Subring.mem_map.2 ⟨linearRecurrenceDef_148 m (I 0) l, huB l, sum_mem_lem_242 m (I 0) l⟩
  have hAB : ∀ a ∈ A, a ∈ B := by
    intro a ha
    have h1 : T.φ a ∈ B.map T.φ := (Subring.closure_le.2 hgB) ((h_measurable_hyp_14 a).1 ha)
    obtain ⟨b, hb, hba⟩ := Subring.mem_map.1 h1
    rwa [← T.φ.injective hba]
  refine ⟨⟨⟨I, rfl, t, d, ht⟩, e, u, cs, A, ⟨hdu, c', h_step_hyp_19258, u', rfl, ?_⟩, hA,
    fun i a ha => ((h_mem_hyp_1060 a).1 (hAB a ha)).2 i⟩, rfl, h_step_hyp_61118, hSA⟩
  intro y hy
  rcases hy with rfl | rfl
  · show ∏ f ∈ S, MatrixLinearNs1836 f ∈ Subring.closure _
    exact prod_mem fun f hf => by rw [← hPG f hf]; exact mvpoly_poly_mem_lem_174 m cs (PolynomialRingsNs1390 f) (hcs _ (h_mem_hyp_832 f hf))
  · rw [← hPJ]; exact mvpoly_poly_mem_lem_174 m cs ArtinGaloisNs2522 (hcs _ h_mem_hyp_3820)

end PureShimura.MatrixLinearNs2048
