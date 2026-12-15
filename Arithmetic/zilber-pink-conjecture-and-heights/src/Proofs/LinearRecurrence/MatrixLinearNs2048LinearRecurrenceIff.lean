import Mathlib
import Proofs.SchemesCurves.MatrixLinearNs2048ContEq14

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs2048

open ArtinGaloisNs1350 (CombinatoricsGraphNs618 AlgebraicNumbers MatrixLinearNs2814)

section h_step_hyp_5552
variable {T : CombinatoricsGraphNs618}

theorem linear_recurrence_iff_lem_20 {j : ℕ} {f : T.R} : T.PolynomialRingsNs64 j f ↔ ∀ (s : ℂˣ) x, T.ev (s • x) f = s.1 ^ j * T.ev x f := Iff.rfl

theorem linear_recurrence_eq_lem_778 (j : ℕ) : T.PolynomialRingsNs64 j 0 := linear_recurrence_iff_lem_20.2 fun s x => by simp

theorem linear_recurrence_eq_lem_462 : T.PolynomialRingsNs64 0 1 := linear_recurrence_iff_lem_20.2 fun s x => by simp

theorem linear_recurrence_eq_lem_908 (q : AlgebraicNumbers) : T.PolynomialRingsNs64 0 (algebraMap AlgebraicNumbers T.R q) := linear_recurrence_iff_lem_20.2 fun s x => by simp

theorem linear_recurrence_eq_lem_494 {i j : ℕ} {f g : T.R} (hf : T.PolynomialRingsNs64 i f) (hg : T.PolynomialRingsNs64 j g) : T.PolynomialRingsNs64 (i + j) (f * g) :=
  linear_recurrence_iff_lem_20.2 fun s x => by rw [map_mul, map_mul, linear_recurrence_iff_lem_20.1 hf s x, linear_recurrence_iff_lem_20.1 hg s x, pow_add]; ring

theorem linear_recurrence_eq_lem_442 {j : ℕ} {f g : T.R} (hf : T.PolynomialRingsNs64 j f) (hg : T.PolynomialRingsNs64 j g) : T.PolynomialRingsNs64 j (f + g) :=
  linear_recurrence_iff_lem_20.2 fun s x => by rw [map_add, map_add, linear_recurrence_iff_lem_20.1 hf s x, linear_recurrence_iff_lem_20.1 hg s x]; ring

theorem linear_recurrence_eq_lem_110 {j : ℕ} {f : T.R} (hf : T.PolynomialRingsNs64 j f) : T.PolynomialRingsNs64 j (-f) :=
  linear_recurrence_iff_lem_20.2 fun s x => by rw [map_neg, map_neg, linear_recurrence_iff_lem_20.1 hf s x]; ring

theorem abs_eq_lem_346 {j : ℕ} {f : T.R} (hf : T.PolynomialRingsNs64 j f) (n : ℕ) : T.PolynomialRingsNs64 (j * n) (f ^ n) := by
  induction n with
  | zero => simpa using (linear_recurrence_eq_lem_462 (T := T))
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact linear_recurrence_eq_lem_494 ih hf

theorem linear_recurrence_eq_zero_lem_64 {f : T.R} (h : ∀ x, T.ev x f = 0) : f = 0 := by
  by_contra hf
  have h1 : LinearIndepOn AlgebraicNumbers id ({f} : Set T.R) := (linearIndepOn_singleton_iff AlgebraicNumbers).2 hf
  have h3 := (linearIndepOn_singleton_iff ℂ).1 (T.ind _ h1)
  exact h3 (funext h)

theorem linear_recurrence_eq_zero_of_sum_lem (N l : ℕ) (c : ℕ → ℂ) (A : ℂ)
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

theorem linear_recurrence_eq_zero_of_sum_lem_4 {N j : ℕ} {f : T.R} {g : ℕ → T.R} (hf : T.PolynomialRingsNs64 j f) (hg : ∀ i, T.PolynomialRingsNs64 i (g i))
    (h : f = ∑ i ∈ Finset.range N, g i) :
    (∀ i ∈ Finset.range N, g i = if i = j then f else 0) ∧ (j ∉ Finset.range N → f = 0) := by
  have key : ∀ x, (∀ i ∈ Finset.range N, T.ev x (g i) = if i = j then T.ev x f else 0) ∧
      (j ∉ Finset.range N → T.ev x f = 0) := by
    intro x
    apply linear_recurrence_eq_zero_of_sum_lem N j (fun i => T.ev x (g i)) (T.ev x f)
    intro s hs
    have e := linear_recurrence_iff_lem_20.1 hf (Units.mk0 s hs) x
    rw [Units.val_mk0] at e
    calc ∑ i ∈ Finset.range N, s ^ i * T.ev x (g i)
        = ∑ i ∈ Finset.range N, T.ev (Units.mk0 s hs • x) (g i) := Finset.sum_congr rfl fun i _ => by
          rw [linear_recurrence_iff_lem_20.1 (hg i) (Units.mk0 s hs) x, Units.val_mk0]
      _ = T.ev (Units.mk0 s hs • x) f := by rw [h, map_sum]
      _ = s ^ j * T.ev x f := e
  refine ⟨fun i hi => ?_, fun hj => linear_recurrence_eq_zero_lem_64 fun x => (key x).2 hj⟩
  by_cases hij : i = j
  · rw [if_pos hij]
    apply sub_eq_zero.1
    apply linear_recurrence_eq_zero_lem_64; intro x
    rw [map_sub, (key x).1 i hi, if_pos hij, sub_self]
  · rw [if_neg hij]
    apply linear_recurrence_eq_zero_lem_64; intro x
    rw [(key x).1 i hi, if_neg hij]

theorem linear_recurrence_eq_lem_948 {j l : ℕ} {a g : T.R} (hg0 : g ≠ 0) (hg : T.PolynomialRingsNs64 j g) (h_le_hyp_8424 : T.PolynomialRingsNs64 (l + j) (a * g)) : T.PolynomialRingsNs64 l a := by
  obtain ⟨N, c, hc, ha⟩ := T.matrixLinearDef_1292 a
  have witt_subspace_eq_zero_lem_174 : ∀ i ∈ Finset.range N, i ≠ l → c i = 0 := by
    intro i hi artin_galois_eq_lem_4524
    have hm : c i * g = 0 := by
      apply linear_recurrence_eq_zero_lem_64; intro x
      rw [map_mul]
      by_cases hgx : T.ev x g = 0
      · rw [hgx, mul_zero]
      · have hp := (linear_recurrence_eq_zero_of_sum_lem N l (fun i => T.ev x (c i)) (T.ev x a) ?_).1 i hi
        · have hp' : T.ev x (c i) = if i = l then T.ev x a else 0 := hp
          rw [hp', if_neg artin_galois_eq_lem_4524, zero_mul]
        · intro s hs
          have e1 := linear_recurrence_iff_lem_20.1 h_le_hyp_8424 (Units.mk0 s hs) x
          have e2 := linear_recurrence_iff_lem_20.1 hg (Units.mk0 s hs) x
          rw [Units.val_mk0] at e1 e2
          have matrix_linear_eq_lem_9940 : T.ev (Units.mk0 s hs • x) a = s ^ l * T.ev x a := by
            rw [map_mul, e2, map_mul, pow_add] at e1
            have hsj : s ^ j * T.ev x g ≠ 0 := mul_ne_zero (pow_ne_zero _ hs) hgx
            apply mul_right_cancel₀ hsj
            rw [e1]; ring
          calc ∑ i ∈ Finset.range N, s ^ i * T.ev x (c i)
              = ∑ i ∈ Finset.range N, T.ev (Units.mk0 s hs • x) (c i) := Finset.sum_congr rfl fun i _ => by
                rw [linear_recurrence_iff_lem_20.1 (hc i) (Units.mk0 s hs) x, Units.val_mk0]
            _ = T.ev (Units.mk0 s hs • x) a := by rw [← map_sum, ← ha]
            _ = s ^ l * T.ev x a := matrix_linear_eq_lem_9940
    exact (mul_eq_zero.1 hm).resolve_right hg0
  by_cases hl : l ∈ Finset.range N
  · rw [ha, Finset.sum_eq_single_of_mem l hl (fun i hi artin_galois_eq_lem_4524 => witt_subspace_eq_zero_lem_174 i hi artin_galois_eq_lem_4524)]
    exact hc l
  · rw [ha, Finset.sum_eq_zero (fun i hi => witt_subspace_eq_zero_lem_174 i hi (fun h => hl (h ▸ hi)))]
    exact linear_recurrence_eq_lem_778 l

theorem linear_recurrence_mem_lem_32 {A : Subgroup T.G} {f g : T.R} (hf : f ∈ T.polynomial_rings_exists_lem A) (hg : g ∈ T.polynomial_rings_exists_lem A) : f * g ∈ T.polynomial_rings_exists_lem A :=
  fun γ hγ => by rw [map_mul, hf γ hγ, hg γ hγ]
theorem linear_recurrence_mem_lem_68 {A : Subgroup T.G} {f g : T.R} (hf : f ∈ T.polynomial_rings_exists_lem A) (hg : g ∈ T.polynomial_rings_exists_lem A) : f + g ∈ T.polynomial_rings_exists_lem A :=
  fun γ hγ => by rw [map_add, hf γ hγ, hg γ hγ]
theorem linear_recurrence_mem_lem_24 {A : Subgroup T.G} {f : T.R} (hf : f ∈ T.polynomial_rings_exists_lem A) : -f ∈ T.polynomial_rings_exists_lem A :=
  fun γ hγ => by rw [map_neg, hf γ hγ]
theorem linear_recurrence_mem_lem_82 {A : Subgroup T.G} : (1 : T.R) ∈ T.polynomial_rings_exists_lem A := fun γ _ => map_one _
theorem linear_recurrence_mem_lem_98 {A : Subgroup T.G} : (0 : T.R) ∈ T.polynomial_rings_exists_lem A := fun γ _ => map_zero _
theorem linear_recurrence_mem_lem {A : Subgroup T.G} {f : T.R} (hf : f ∈ T.polynomial_rings_exists_lem A) (n : ℕ) : f ^ n ∈ T.polynomial_rings_exists_lem A :=
  fun γ hγ => by rw [map_pow, hf γ hγ]
theorem linear_recurrence_mem_lem_104 (f : T.R) : f ∈ T.polynomial_rings_exists_lem ⊥ := fun γ hγ => by
  rw [Subgroup.mem_bot.1 hγ, map_one, AlgEquiv.one_apply]

variable {A : Subgroup T.G} {x : T.X}

theorem linear_recurrence_eq_lem_438 {a : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x a c') : c = c' := by
  obtain ⟨j, f, -, g, -, -, -, hg, ha, hc⟩ := h
  obtain ⟨j', f', -, g', -, -, -, hg', ha', hc'⟩ := h'
  have e : f * g' = f' * g := IsFractionRing.injective T.R T.Ω (by rw [map_mul, map_mul, ← ha, ← ha']; ring)
  have e2 := congrArg (T.ev x) e
  rw [map_mul, map_mul, ← hc, ← hc'] at e2
  have : (c - c') * (T.ev x g * T.ev x g') = 0 := by linear_combination e2
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h (mul_ne_zero hg hg')

theorem linear_recurrence_eq_lem_28 {a b : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x b c') : Val A x (a + b) (c + c') := by
  obtain ⟨j, f, hf, g, hg, artin_galois_eq_lem_6832, matrix_linear_eq_lem_5466, hx, ha, hc⟩ := h
  obtain ⟨j', f', hf', g', hg', h_diff_hyp_66, h_le_hyp_3794, hx', ha', hc'⟩ := h'
  refine ⟨j + j', f * g' + f' * g, linear_recurrence_mem_lem_68 (linear_recurrence_mem_lem_32 hf hg') (linear_recurrence_mem_lem_32 hf' hg), g * g', linear_recurrence_mem_lem_32 hg hg',
    linear_recurrence_eq_lem_442 (linear_recurrence_eq_lem_494 artin_galois_eq_lem_6832 h_le_hyp_3794) (by rw [add_comm]; exact linear_recurrence_eq_lem_494 h_diff_hyp_66 matrix_linear_eq_lem_5466), linear_recurrence_eq_lem_494 matrix_linear_eq_lem_5466 h_le_hyp_3794,
    by rw [map_mul]; exact mul_ne_zero hx hx', ?_, ?_⟩
  · simp only [map_add, map_mul]; rw [← ha, ← ha']; ring
  · simp only [map_add, map_mul]; rw [← hc, ← hc']; ring

theorem linear_recurrence_eq_lem_120 {a b : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x b c') : Val A x (a * b) (c * c') := by
  obtain ⟨j, f, hf, g, hg, artin_galois_eq_lem_6832, matrix_linear_eq_lem_5466, hx, ha, hc⟩ := h
  obtain ⟨j', f', hf', g', hg', h_diff_hyp_66, h_le_hyp_3794, hx', ha', hc'⟩ := h'
  refine ⟨j + j', f * f', linear_recurrence_mem_lem_32 hf hf', g * g', linear_recurrence_mem_lem_32 hg hg', linear_recurrence_eq_lem_494 artin_galois_eq_lem_6832 h_diff_hyp_66, linear_recurrence_eq_lem_494 matrix_linear_eq_lem_5466 h_le_hyp_3794,
    by rw [map_mul]; exact mul_ne_zero hx hx', ?_, ?_⟩
  · simp only [map_mul]; rw [← ha, ← ha']; ring
  · simp only [map_mul]; rw [← hc, ← hc']; ring

theorem linear_recurrence_eq_lem_578 {a : T.F} {c : ℂ} (h : Val A x a c) : Val A x (-a) (-c) := by
  obtain ⟨j, f, hf, g, hg, artin_galois_eq_lem_6832, matrix_linear_eq_lem_5466, hx, ha, hc⟩ := h
  refine ⟨j, -f, linear_recurrence_mem_lem_24 hf, g, hg, linear_recurrence_eq_lem_110 artin_galois_eq_lem_6832, matrix_linear_eq_lem_5466, hx, ?_, ?_⟩
  · simp only [map_neg]; rw [← ha]; ring
  · simp only [map_neg]; rw [← hc]; ring

theorem linear_recurrence_eq_lem_136 : Val A x (0 : T.F) 0 :=
  ⟨0, 0, linear_recurrence_mem_lem_98, 1, linear_recurrence_mem_lem_82, linear_recurrence_eq_lem_778 0, linear_recurrence_eq_lem_462, by simp, by simp, by simp⟩

theorem linear_recurrence_ne_zero_lem_4 : Val A x (1 : T.F) 1 :=
  ⟨0, 1, linear_recurrence_mem_lem_82, 1, linear_recurrence_mem_lem_82, linear_recurrence_eq_lem_462, linear_recurrence_eq_lem_462, by simp, by simp, by simp⟩

theorem linear_recurrence_eq_lem_294 {a : T.F} {c : ℂ} (h : Val A x a c) (hc0 : c ≠ 0) : Val A x a⁻¹ c⁻¹ := by
  obtain ⟨j, f, hf, g, hg, artin_galois_eq_lem_6832, matrix_linear_eq_lem_5466, hx, ha, hc⟩ := h
  have hfx : T.ev x f ≠ 0 := by rw [← hc]; exact mul_ne_zero hc0 hx
  have core_arithmetic_eq_zero_lem_46 : T.ι f ≠ 0 := by
    intro h0; apply hfx
    rw [(IsFractionRing.injective T.R T.Ω (h0.trans (map_zero _).symm)), map_zero]
  have hφ : T.φ a ≠ 0 := by intro h0; apply core_arithmetic_eq_zero_lem_46; rw [← ha, h0, zero_mul]
  refine ⟨j, g, hg, f, hf, matrix_linear_eq_lem_5466, artin_galois_eq_lem_6832, hfx, ?_, ?_⟩
  · rw [map_inv₀, ← ha]; field_simp
  · rw [← hc]; field_simp

end h_step_hyp_5552

def linearRecurrenceDef_30 (T : CombinatoricsGraphNs618) (A : Subgroup T.G) (x : T.X) : Subring T.F where
  carrier := {a | ∃ c, Val A x a c}
  mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, linear_recurrence_eq_lem_120 h h'⟩
  one_mem' := ⟨1, linear_recurrence_ne_zero_lem_4⟩
  add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, linear_recurrence_eq_lem_28 h h'⟩
  zero_mem' := ⟨0, linear_recurrence_eq_lem_136⟩
  neg_mem' := fun ⟨_, h⟩ => ⟨_, linear_recurrence_eq_lem_578 h⟩

theorem linear_recurrence_iff_lem_84 {T : CombinatoricsGraphNs618} {A : Subgroup T.G} {x : T.X} {a : T.F} : a ∈ linearRecurrenceDef_30 T A x ↔ ∃ c, Val A x a c := Iff.rfl

def linearRecurrenceDef_204 (T : CombinatoricsGraphNs618) (A : Subgroup T.G) (x : T.X) : linearRecurrenceDef_30 T A x →+* ℂ where
  toFun a := Classical.choose a.2
  map_one' := linear_recurrence_eq_lem_438 (Classical.choose_spec (linearRecurrenceDef_30 T A x).one_mem) linear_recurrence_ne_zero_lem_4
  map_mul' a b := linear_recurrence_eq_lem_438 (Classical.choose_spec (a * b).2) (linear_recurrence_eq_lem_120 (Classical.choose_spec a.2) (Classical.choose_spec b.2))
  map_zero' := linear_recurrence_eq_lem_438 (Classical.choose_spec (linearRecurrenceDef_30 T A x).zero_mem) linear_recurrence_eq_lem_136
  map_add' a b := linear_recurrence_eq_lem_438 (Classical.choose_spec (a + b).2) (linear_recurrence_eq_lem_28 (Classical.choose_spec a.2) (Classical.choose_spec b.2))

theorem linear_recurrence_iff_lem_72 {T : CombinatoricsGraphNs618} {A : Subgroup T.G} {x : T.X} (a : linearRecurrenceDef_30 T A x) : Val A x a.1 (linearRecurrenceDef_204 T A x a) :=
  Classical.choose_spec a.2

theorem linear_recurrence_ne_zero_lem_16 (T : CombinatoricsGraphNs618) (A : Subgroup T.G) (x : T.X) : ∃ (L : Subring T.F) (ε : L →+* ℂ),
    (∀ a c, Val A x a c ↔ ∃ h : a ∈ L, ε ⟨a, h⟩ = c) ∧ ∀ a : L, ε a ≠ 0 → a.1⁻¹ ∈ L := by
  refine ⟨linearRecurrenceDef_30 T A x, linearRecurrenceDef_204 T A x, fun a c => ⟨fun h => ⟨⟨c, h⟩, linear_recurrence_eq_lem_438 (linear_recurrence_iff_lem_72 ⟨a, ⟨c, h⟩⟩) h⟩, ?_⟩, ?_⟩
  · rintro ⟨ha, rfl⟩; exact linear_recurrence_iff_lem_72 ⟨a, ha⟩
  · intro a ha; exact ⟨_, linear_recurrence_eq_lem_294 (linear_recurrence_iff_lem_72 a) ha⟩

def IsLinearRecurrenceMemPred8 {S : Type} [Ring S] (T : CombinatoricsGraphNs618) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) : T.F :=
  Classical.choose (RingHom.mem_range.1 (h s))

theorem linear_recurrence_eq_lem_998 {S : Type} [Ring S] (T : CombinatoricsGraphNs618) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) :
    T.φ (IsLinearRecurrenceMemPred8 T Ψ h s) = Ψ s := Classical.choose_spec (RingHom.mem_range.1 (h s))

def linearRecurrenceDef_244 {S : Type} [Ring S] (T : CombinatoricsGraphNs618) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) : S →+* T.F where
  toFun := IsLinearRecurrenceMemPred8 T Ψ h
  map_one' := T.φ.injective (by rw [linear_recurrence_eq_lem_998, map_one, map_one])
  map_mul' a b := T.φ.injective (by rw [linear_recurrence_eq_lem_998, map_mul, map_mul, linear_recurrence_eq_lem_998, linear_recurrence_eq_lem_998])
  map_zero' := T.φ.injective (by rw [linear_recurrence_eq_lem_998, map_zero, map_zero])
  map_add' a b := T.φ.injective (by rw [linear_recurrence_eq_lem_998, map_add, map_add, linear_recurrence_eq_lem_998, linear_recurrence_eq_lem_998])

theorem linear_recurrence_eq_lem_250 {S : Type} [Ring S] (T : CombinatoricsGraphNs618) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) :
    T.φ (linearRecurrenceDef_244 T Ψ h s) = Ψ s := linear_recurrence_eq_lem_998 T Ψ h s

section h_step_hyp_22356
variable {T : CombinatoricsGraphNs618}

def linearRecurrenceDef_54 (T : CombinatoricsGraphNs618) (g : T.G) : T.Ω ≃+* T.Ω := T.ext (T.ρ g).toRingEquiv

theorem linear_recurrence_eq_lem_750 (g : T.G) (r : T.R) : linearRecurrenceDef_54 T g (T.ι r) = T.ι (T.ρ g r) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ r

theorem linear_recurrence_eq_lem_980 (g : T.G) (r : T.R) : T.ρ g (T.ρ g⁻¹ r) = r := by
  rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]

theorem linear_recurrence_eq_lem_660 (g : T.G) (y : T.Ω) : linearRecurrenceDef_54 T g (linearRecurrenceDef_54 T g⁻¹ y) = y := by
  have : ((linearRecurrenceDef_54 T g).toRingHom.comp (linearRecurrenceDef_54 T g⁻¹).toRingHom) = RingHom.id T.Ω := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors T.R)
    ext r
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingHom.id_apply]
    rw [linear_recurrence_eq_lem_750, linear_recurrence_eq_lem_750, linear_recurrence_eq_lem_980]
  exact congrArg (fun ψ => ψ y) this

theorem linear_recurrence_eq_lem_196 (g : T.G) (f : T.R) (x : T.X) : T.ev x (T.ρ g f) = T.ev (g⁻¹ • x) f := by
  have := T.matrix_linear_eq_lem_3452 g f (g⁻¹ • x)
  rwa [smul_inv_smul] at this

theorem linear_recurrence_mem_lem_36 {j : ℕ} {f : T.R} (g : T.G) (hf : T.PolynomialRingsNs64 j f) : T.PolynomialRingsNs64 j (T.ρ g f) :=
  linear_recurrence_iff_lem_20.2 fun s x => by rw [linear_recurrence_eq_lem_196, linear_recurrence_eq_lem_196, T.polynomialRingsDef_124, linear_recurrence_iff_lem_20.1 hf]

theorem linear_recurrence_mem_lem_114 (g : T.G) (a : T.F) : linearRecurrenceDef_54 T g (T.φ a) ∈ T.φ.range := by
  obtain ⟨j, f, h, hf, hh, ha⟩ := (T.matrix_linear_iff_lem_150 (T.φ a)).1 (RingHom.mem_range_self _ _)
  refine (T.matrix_linear_iff_lem_150 _).2 ⟨j, T.ρ g f, T.ρ g h, linear_recurrence_mem_lem_36 g hf, linear_recurrence_mem_lem_36 g hh, ?_⟩
  rw [ha, map_div₀, linear_recurrence_eq_lem_750, linear_recurrence_eq_lem_750]

def linearRecurrenceDef_102 (T : CombinatoricsGraphNs618) (g : T.G) : T.F →+* T.F :=
  linearRecurrenceDef_244 T ((linearRecurrenceDef_54 T g).toRingHom.comp T.φ) (fun a => linear_recurrence_mem_lem_114 g a)

theorem linear_recurrence_iff_lem_66 (g : T.G) (a : T.F) : T.φ (linearRecurrenceDef_102 T g a) = linearRecurrenceDef_54 T g (T.φ a) :=
  linear_recurrence_eq_lem_250 T _ _ a

theorem linear_recurrence_iff_lem_26 (T : CombinatoricsGraphNs618) : ∀ g : T.G, ∃ π, PolynomialRingsNs1260 g π ∧ ∀ x a c, Val ⊥ x (π a) c ↔ Val ⊥ (g • x) a c := by
  intro g
  refine ⟨linearRecurrenceDef_102 T g⁻¹, fun a => linear_recurrence_iff_lem_66 g⁻¹ a, fun x a c => ⟨?_, ?_⟩⟩
  · rintro ⟨j, f, -, h, -, artin_galois_eq_lem_6832, h_step_hyp_60666, hx, ha, hc⟩
    refine ⟨j, T.ρ g f, linear_recurrence_mem_lem_104 _, T.ρ g h, linear_recurrence_mem_lem_104 _, linear_recurrence_mem_lem_36 g artin_galois_eq_lem_6832, linear_recurrence_mem_lem_36 g h_step_hyp_60666,
      by rwa [T.matrix_linear_eq_lem_3452], ?_, by rw [T.matrix_linear_eq_lem_3452, T.matrix_linear_eq_lem_3452]; exact hc⟩
    rw [linear_recurrence_iff_lem_66] at ha
    have := congrArg (linearRecurrenceDef_54 T g) ha
    rwa [map_mul, linear_recurrence_eq_lem_660, linear_recurrence_eq_lem_750, linear_recurrence_eq_lem_750] at this
  · rintro ⟨j, f, -, h, -, artin_galois_eq_lem_6832, h_step_hyp_60666, hx, ha, hc⟩
    refine ⟨j, T.ρ g⁻¹ f, linear_recurrence_mem_lem_104 _, T.ρ g⁻¹ h, linear_recurrence_mem_lem_104 _, linear_recurrence_mem_lem_36 g⁻¹ artin_galois_eq_lem_6832, linear_recurrence_mem_lem_36 g⁻¹ h_step_hyp_60666,
      by rwa [linear_recurrence_eq_lem_196, inv_inv], ?_, by rw [linear_recurrence_eq_lem_196, linear_recurrence_eq_lem_196, inv_inv]; exact hc⟩
    rw [linear_recurrence_iff_lem_66, ← linear_recurrence_eq_lem_750, ← linear_recurrence_eq_lem_750, ← map_mul, ha]

theorem linear_recurrence_ne_zero_lem_40 {f : T.R} {x : T.X} (h : T.ev x f ≠ 0) : T.ι f ≠ 0 := by
  intro h0; apply h
  rw [IsFractionRing.injective T.R T.Ω (h0.trans (map_zero _).symm), map_zero]

theorem linear_recurrence_mem_lem_132 (m : T.MatrixLinearNs1644) (i0 l : m.κ) : T.ι (m.z l) / T.ι (m.z i0) ∈ T.φ.range :=
  (T.matrix_linear_iff_lem_150 _).2 ⟨1, m.z l, m.z i0, m.matrix_linear_mem_lem_1776 l, m.matrix_linear_mem_lem_1776 i0, rfl⟩

def linearRecurrenceDef_220 (m : T.MatrixLinearNs1644) (i0 l : m.κ) : T.F := Classical.choose (RingHom.mem_range.1 (linear_recurrence_mem_lem_132 m i0 l))

theorem sum_mem_lem_682 (m : T.MatrixLinearNs1644) (i0 l : m.κ) : T.φ (linearRecurrenceDef_220 m i0 l) = T.ι (m.z l) / T.ι (m.z i0) :=
  Classical.choose_spec (RingHom.mem_range.1 (linear_recurrence_mem_lem_132 m i0 l))

theorem sum_mem_lem_300 {ι : Type} (s : Finset ι) (D : ι → Derivation ℤ T.F T.F) (a : T.F) :
    (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, ih]

theorem sum_eq_lem_1880 (D : Derivation ℤ T.F T.F) (y : T.F) : D y = ∑ a, T.d.repr D a * T.d a y := by
  conv_lhs => rw [← T.d.sum_repr D]
  rw [sum_mem_lem_300]
  simp only [Derivation.smul_apply, smul_eq_mul]

theorem sum_eq_lem_1132 {n : ℕ} (hn : n = T.n) (t : Fin n → T.F) (d : Fin n → Derivation ℤ T.F T.F)
    (ht : ∀ i b, d i (t b) = if i = b then 1 else 0) (D : Derivation ℤ T.F T.F) (a : T.F) :
    D a = ∑ j, D (t j) * d j a := by
  subst hn
  have hNM : (Matrix.of fun i a => T.d.repr (d i) a) * (Matrix.of fun a b => T.d a (t b)) = 1 := by
    ext i b
    rw [Matrix.mul_apply, Matrix.one_apply, ← ht i b, sum_eq_lem_1880 (d i) (t b)]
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
        rw [sum_eq_lem_1880 D (t j), sum_eq_lem_1880 (d j) a, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a'', (∑ j, (∑ a', T.d.repr D a' * T.d a' (t j)) * T.d.repr (d j) a'') * T.d a'' a := by
        rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    _ = ∑ a'', T.d.repr D a'' * T.d a'' a := Finset.sum_congr rfl fun a'' _ => by rw [key]
    _ = D a := (sum_eq_lem_1880 D a).symm

theorem linear_recurrence_eq_lem_912 (m : T.MatrixLinearNs1644) (x : T.X) : ∃ c : MatrixLinearNs1998 m T.n, c.ArtinGaloisNs846 x := by
  obtain ⟨I, hI, -⟩ := m.core_arithmetic_eq_lem_19028 x
  let t : Fin T.n → T.F := fun b => linearRecurrenceDef_220 m (I 0) (I b.succ)
  have hM : (Matrix.of fun a b => T.d a (t b)).det ≠ 0 := by
    intro h0
    have hj := m.jac I t (fun b => sum_mem_lem_682 m (I 0) (I b.succ))
    rw [CombinatoricsGraphNs618.convex_measure_eq_lem_7024, h0, zero_pow T.kpos.ne', mul_zero, map_zero, mul_zero, mul_zero] at hj
    apply hI
    rw [map_mul, IsFractionRing.injective T.R T.Ω (hj.trans (map_zero _).symm), map_zero, mul_zero]
  let d : Fin T.n → Derivation ℤ T.F T.F := fun i => ∑ a, (Matrix.of fun a b => T.d a (t b))⁻¹ i a • T.d a
  refine ⟨⟨I, rfl, t, d, fun b => ⟨sum_mem_lem_682 m (I 0) (I b.succ), fun i => ?_⟩⟩, hI⟩
  show (∑ a, (Matrix.of fun a b => T.d a (t b))⁻¹ i a • T.d a) (t b) = _
  rw [sum_mem_lem_300]
  simp only [Derivation.smul_apply, smul_eq_mul]
  have := congrFun (congrFun (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hM)) i) b
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  simpa only [Matrix.of_apply] using this

theorem linear_recurrence_eq_zero_lem_6 {K : Type} [Field K] (ψ : AlgebraicNumbers →+* K) (D : Derivation ℤ K K) (q : AlgebraicNumbers) : D (ψ q) = 0 := by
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

theorem linear_recurrence_mem_lem_100 (m : T.MatrixLinearNs1644) {γ : T.G} (hγ : γ ∈ m.Γ) (l : m.κ) : T.ρ γ (m.z l) = m.z l :=
  (m.full _).2 (Algebra.subset_adjoin ⟨l, rfl⟩) γ hγ

theorem linear_recurrence_eq_lem_1010 (m : T.MatrixLinearNs1644) {γ : T.G} (hγ : γ ∈ m.Γ) (i0 l : m.κ) : linearRecurrenceDef_102 T γ (linearRecurrenceDef_220 m i0 l) = linearRecurrenceDef_220 m i0 l :=
  T.φ.injective (by rw [linear_recurrence_iff_lem_66, sum_mem_lem_682, map_div₀, linear_recurrence_eq_lem_750, linear_recurrence_eq_lem_750, linear_recurrence_mem_lem_100 m hγ, linear_recurrence_mem_lem_100 m hγ])

theorem linear_recurrence_mem_lem_74 (γ : T.G) (a : T.F) : linearRecurrenceDef_102 T γ (linearRecurrenceDef_102 T γ⁻¹ a) = a :=
  T.φ.injective (by rw [linear_recurrence_iff_lem_66, linear_recurrence_iff_lem_66, linear_recurrence_eq_lem_660])

theorem linear_recurrence_eq_lem_318 (m : T.MatrixLinearNs1644) (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F) (d : Fin T.n → Derivation ℤ T.F T.F)
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)))
    (hdt : ∀ i b, d i (t b) = if i = b then 1 else 0) {γ : T.G} (hγ : γ ∈ m.Γ) (i : Fin T.n) (a : T.F)
    (ha : linearRecurrenceDef_102 T γ⁻¹ a = a) : linearRecurrenceDef_102 T γ (d i a) = d i a := by
  have h_eq_hyp_8968 : ∀ b, linearRecurrenceDef_102 T γ⁻¹ (t b) = t b := fun b => T.φ.injective (by
    rw [linear_recurrence_iff_lem_66, ht, map_div₀, linear_recurrence_eq_lem_750, linear_recurrence_eq_lem_750, linear_recurrence_mem_lem_100 m (inv_mem hγ), linear_recurrence_mem_lem_100 m (inv_mem hγ)])
  let D' : Derivation ℤ T.F T.F := Derivation.mk'
    { toFun := fun a => linearRecurrenceDef_102 T γ (d i (linearRecurrenceDef_102 T γ⁻¹ a)),
      map_add' := fun a b => by simp only [map_add],
      map_smul' := fun r a => by simp only [map_zsmul, RingHom.id_apply] }
    (fun a b => by
      show linearRecurrenceDef_102 T γ (d i (linearRecurrenceDef_102 T γ⁻¹ (a * b))) = a • linearRecurrenceDef_102 T γ (d i (linearRecurrenceDef_102 T γ⁻¹ b)) + b • linearRecurrenceDef_102 T γ (d i (linearRecurrenceDef_102 T γ⁻¹ a))
      rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, linear_recurrence_mem_lem_74, linear_recurrence_mem_lem_74,
        smul_eq_mul, smul_eq_mul])
  have h_step_hyp_59214 : ∀ b, D' (t b) = if i = b then 1 else 0 := by
    intro b
    show linearRecurrenceDef_102 T γ (d i (linearRecurrenceDef_102 T γ⁻¹ (t b))) = _
    rw [h_eq_hyp_8968, hdt]
    split_ifs <;> simp
  have h := sum_eq_lem_1132 rfl t d hdt D' a
  simp only [h_step_hyp_59214, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
  have h2 : D' a = linearRecurrenceDef_102 T γ (d i a) := by show linearRecurrenceDef_102 T γ (d i (linearRecurrenceDef_102 T γ⁻¹ a)) = _; rw [ha]
  rw [← h2, h]

theorem linear_recurrence_mem_lem_118 (m : T.MatrixLinearNs1644) (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F) (d : Fin T.n → Derivation ℤ T.F T.F)
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)))
    (hdt : ∀ i b, d i (t b) = if i = b then 1 else 0) (x : T.X) (hx : T.ev x (m.z (I 0) * m.J I) ≠ 0)
    (i : Fin T.n) (l : m.κ) : d i (linearRecurrenceDef_220 m (I 0) l) ∈ linearRecurrenceDef_30 T m.Γ x := by
  set u := linearRecurrenceDef_220 m (I 0) l with hu
  have matrix_eq_zero_lem_168 : T.ev x (m.J I) ≠ 0 := right_ne_zero_of_mul (by rwa [map_mul] at hx)
  have matrix_linear_eq_lem_5150 : ∀ a', T.d a' u = ∑ j, T.d a' (t j) * d j u := fun a' => sum_eq_lem_1132 rfl t d hdt (T.d a') u
  have hI0 : (Function.update I i.succ l) 0 = I 0 := Function.update_of_ne (Fin.succ_ne_zero i).symm l I
  have h_eq_zero_hyp_122 : ∀ b, T.φ ((Function.update t i u) b) = T.ι (m.z ((Function.update I i.succ l) b.succ)) / T.ι (m.z ((Function.update I i.succ l) 0)) := by
    intro b; rw [hI0]
    by_cases hb : b = i
    · subst hb; rw [Function.update_self, Function.update_self]; exact sum_mem_lem_682 m (I 0) l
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
    rw [← linear_recurrence_eq_lem_750, hr0, map_mul, linear_recurrence_eq_lem_750, m.matrixLinearDef_602 I γ hγ, ← linear_recurrence_iff_lem_66,
      linear_recurrence_eq_lem_318 m I t d ht hdt hγ i u (linear_recurrence_eq_lem_1010 m (inv_mem hγ) (I 0) l)]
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
    apply linear_recurrence_eq_lem_948 hg10 hg1
    rw [h_le_hyp_9586, show T.k * (T.n + 1) + 1 + mvpolyPolyDef_950 = 1 * (T.k * (T.n + 1)) + (1 + mvpolyPolyDef_950) by ring]
    exact linear_recurrence_eq_lem_494 (abs_eq_lem_346 (m.matrix_linear_mem_lem_1776 (I 0)) _) (linear_recurrence_eq_lem_494 T.val_fld_3136.2 hf1)
  have h_step_hyp_35650 : T.PolynomialRingsNs64 (T.k * (T.n + 1) + 1) abelianHeightsDef_526 := by
    obtain ⟨core_arithmetic_eq_lem_9840, f2, g2, hf2, hg2, matrix_linear_eq_lem_6442⟩ := (T.matrix_linear_iff_lem_150 _).1 (RingHom.mem_range_self T.φ (d i u))
    by_cases h_le_hyp_5922 : g2 = 0
    · have h0 : abelianHeightsDef_526 = 0 := by
        apply IsFractionRing.injective T.R T.Ω
        rw [hr0, matrix_linear_eq_lem_6442, h_le_hyp_5922, map_zero, div_zero, mul_zero]
      rw [h0]; exact linear_recurrence_eq_lem_778 _
    · apply linear_recurrence_eq_lem_948 h_le_hyp_5922 hg2
      have h1 : abelianHeightsDef_526 * g2 = m.J I * f2 := by
        apply IsFractionRing.injective T.R T.Ω
        rw [map_mul, map_mul, hr0, matrix_linear_eq_lem_6442, mul_assoc,
          div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 h_le_hyp_5922)]
      rw [h1]; exact linear_recurrence_eq_lem_494 h_step_hyp_44136 hf2
  exact ⟨T.ev x abelianHeightsDef_526 / T.ev x (m.J I), T.k * (T.n + 1) + 1, abelianHeightsDef_526, h_mem_hyp_3062, m.J I, m.matrixLinearDef_602 I, h_step_hyp_35650, h_step_hyp_44136, matrix_eq_zero_lem_168,
    by rw [hr0, mul_comm], div_mul_cancel₀ _ matrix_eq_zero_lem_168⟩

theorem mvpoly_poly_eq_lem_412 {σ R S : Type} [Fintype σ] [CommSemiring R] [CommSemiring S] (f : R →+* S) (v : σ → S) (c : S)
    {Q : MvPolynomial σ R} {i : ℕ} (hQ : Q.IsHomogeneous i) :
    MvPolynomial.eval₂ f (fun l => c * v l) Q = c ^ i * MvPolynomial.eval₂ f v Q := by
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ l, e l = i := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hQ (MvPolynomial.mem_support_iff.1 he)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

theorem mvpoly_poly_eq_lem_850 (m : T.MatrixLinearNs1644) (x : T.X) (Q : MvPolynomial m.κ AlgebraicNumbers) :
    T.ev x (MvPolynomial.aeval m.z Q) = MvPolynomial.aeval (fun l => T.ev x (m.z l)) Q := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem mvpoly_poly_prop_lem_10 (m : T.MatrixLinearNs1644) {Q : MvPolynomial m.κ AlgebraicNumbers} {i : ℕ} (hQ : Q.IsHomogeneous i) :
    T.PolynomialRingsNs64 i (MvPolynomial.aeval m.z Q) := linear_recurrence_iff_lem_20.2 fun s x => by
  rw [mvpoly_poly_eq_lem_850, mvpoly_poly_eq_lem_850]
  have h : (fun l => T.ev (s • x) (m.z l)) = fun l => s.1 * T.ev x (m.z l) :=
    funext fun l => by rw [linear_recurrence_iff_lem_20.1 (m.matrix_linear_mem_lem_1776 l) s x, pow_one]
  rw [h, MvPolynomial.aeval_def, MvPolynomial.aeval_def, mvpoly_poly_eq_lem_412 _ _ _ hQ]

def linearRecurrenceDef_76 (T : CombinatoricsGraphNs618) : AlgebraicNumbers →+* T.F :=
  linearRecurrenceDef_244 T (T.ι.comp (algebraMap AlgebraicNumbers T.R)) (fun q => (T.matrix_linear_iff_lem_150 _).2 ⟨0, algebraMap AlgebraicNumbers T.R q, 1, linear_recurrence_eq_lem_908 q, linear_recurrence_eq_lem_462,
    by rw [RingHom.comp_apply, map_one, div_one]⟩)

theorem linear_recurrence_exists_lem_36 (q : AlgebraicNumbers) : T.φ (linearRecurrenceDef_76 T q) = T.ι (algebraMap AlgebraicNumbers T.R q) := linear_recurrence_eq_lem_250 T _ _ q

theorem linear_recurrence_exists_lem_94 (m : T.MatrixLinearNs1644) {n : ℕ} (c : MatrixLinearNs1998 m n) (x : T.X) (hx : c.ArtinGaloisNs846 x) (i : Fin n) (a : T.F) (z : ℂ)
    (ha : Val m.Γ x a z) : ∃ z', Val m.Γ x (c.d i a) z' := by
  obtain ⟨I, hn, t, d, ht⟩ := c
  subst hn
  have hx' : T.ev x (m.z (I 0) * m.J I) ≠ 0 := hx
  have core_arithmetic_eq_lem_1284 : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)) := fun b => (ht b).1
  have hdt : ∀ i b, d i (t b) = if i = b then 1 else 0 := fun i b => (ht b).2 i
  have h_step_hyp_21172 : T.ev x (m.z (I 0)) ≠ 0 := left_ne_zero_of_mul (by rwa [map_mul] at hx')
  have h_step_hyp_29840 : T.ι (m.z (I 0)) ≠ 0 := linear_recurrence_ne_zero_lem_40 h_step_hyp_21172
  have polynomial_rings_exists_lem_56 : ∀ l, m.z l ∈ T.polynomial_rings_exists_lem m.Γ := fun l γ hγ => linear_recurrence_mem_lem_100 m hγ l
  have hu : ∀ l, linearRecurrenceDef_220 m (I 0) l ∈ linearRecurrenceDef_30 T m.Γ x := fun l =>
    ⟨T.ev x (m.z l) / T.ev x (m.z (I 0)), 1, m.z l, polynomial_rings_exists_lem_56 l, m.z (I 0), polynomial_rings_exists_lem_56 _, m.matrix_linear_mem_lem_1776 l, m.matrix_linear_mem_lem_1776 _, h_step_hyp_21172,
      by rw [sum_mem_lem_682, div_mul_cancel₀ _ h_step_hyp_29840], div_mul_cancel₀ _ h_step_hyp_21172⟩
  have abs_eq_lem_1044 : ∀ q, linearRecurrenceDef_76 T q ∈ linearRecurrenceDef_30 T m.Γ x := fun q =>
    ⟨T.ev x (algebraMap AlgebraicNumbers T.R q), 0, algebraMap AlgebraicNumbers T.R q, fun γ _ => AlgEquiv.commutes _ _, 1, linear_recurrence_mem_lem_82,
      linear_recurrence_eq_lem_908 q, linear_recurrence_eq_lem_462, by simp, by rw [linear_recurrence_exists_lem_36, map_one, mul_one], by rw [map_one, mul_one]⟩
  have hψ : ∀ P : MvPolynomial m.κ AlgebraicNumbers, MvPolynomial.eval₂Hom (linearRecurrenceDef_76 T) (fun l => linearRecurrenceDef_220 m (I 0) l) P ∈ linearRecurrenceDef_30 T m.Γ x ∧
      d i (MvPolynomial.eval₂Hom (linearRecurrenceDef_76 T) (fun l => linearRecurrenceDef_220 m (I 0) l) P) ∈ linearRecurrenceDef_30 T m.Γ x := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C q =>
      rw [MvPolynomial.eval₂Hom_C, linear_recurrence_eq_zero_lem_6 (linearRecurrenceDef_76 T) (d i) q]
      exact ⟨abs_eq_lem_1044 q, (linearRecurrenceDef_30 T m.Γ x).zero_mem⟩
    | add p q hp hq =>
      rw [map_add, map_add]
      exact ⟨(linearRecurrenceDef_30 T m.Γ x).add_mem hp.1 hq.1, (linearRecurrenceDef_30 T m.Γ x).add_mem hp.2 hq.2⟩
    | mul_X p l hp =>
      rw [map_mul, MvPolynomial.eval₂Hom_X', Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact ⟨(linearRecurrenceDef_30 T m.Γ x).mul_mem hp.1 (hu l), (linearRecurrenceDef_30 T m.Γ x).add_mem
        ((linearRecurrenceDef_30 T m.Γ x).mul_mem hp.1 (linear_recurrence_mem_lem_118 m I t d core_arithmetic_eq_lem_1284 hdt x hx' i l)) ((linearRecurrenceDef_30 T m.Γ x).mul_mem (hu l) hp.2)⟩
  have h_ne_zero_hyp_196 : ∀ {j : ℕ} {f : T.R}, f ∈ T.polynomial_rings_exists_lem m.Γ → T.PolynomialRingsNs64 j f → ∃ P : MvPolynomial m.κ AlgebraicNumbers,
      T.φ (MvPolynomial.eval₂Hom (linearRecurrenceDef_76 T) (fun l => linearRecurrenceDef_220 m (I 0) l) P) * T.ι (m.z (I 0)) ^ j = T.ι f := by
    intro j f hf artin_galois_eq_lem_6832
    obtain ⟨P, hP⟩ : ∃ P : MvPolynomial m.κ AlgebraicNumbers, MvPolynomial.aeval m.z P = f := by
      have h1 : f ∈ (MvPolynomial.aeval (R := AlgebraicNumbers) m.z).range := by
        rw [← Algebra.adjoin_range_eq_range_aeval]; exact (m.full f).1 hf
      exact (AlgHom.mem_range _).1 h1
    have hsum : f = ∑ i ∈ Finset.range (P.totalDegree + 1),
        MvPolynomial.aeval m.z (MvPolynomial.homogeneousComponent i P) := by
      rw [← map_sum, MvPolynomial.sum_homogeneousComponent, hP]
    obtain ⟨h1, h2⟩ := linear_recurrence_eq_zero_of_sum_lem_4 artin_galois_eq_lem_6832 (fun i => mvpoly_poly_prop_lem_10 m (MvPolynomial.homogeneousComponent_isHomogeneous i P)) hsum
    have h_step_hyp_20038 : f = MvPolynomial.aeval m.z (MvPolynomial.homogeneousComponent j P) := by
      by_cases hj : j ∈ Finset.range (P.totalDegree + 1)
      · have := h1 j hj
        rw [if_pos rfl] at this
        exact this.symm
      · rw [h2 hj, MvPolynomial.homogeneousComponent_eq_zero, map_zero]
        simpa [Finset.mem_range, not_lt] using hj
    refine ⟨MvPolynomial.homogeneousComponent j P, ?_⟩
    have hc : T.φ.comp (linearRecurrenceDef_76 T) = T.ι.comp (algebraMap AlgebraicNumbers T.R) := RingHom.ext fun q => linear_recurrence_exists_lem_36 q
    have hu' : (T.φ ∘ fun l => linearRecurrenceDef_220 m (I 0) l) = fun l => (T.ι (m.z (I 0)))⁻¹ * (T.ι ∘ m.z) l :=
      funext fun l => by simp only [Function.comp, sum_mem_lem_682, div_eq_inv_mul]
    rw [h_step_hyp_20038, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, hc, hu',
      mvpoly_poly_eq_lem_412 _ _ _ (MvPolynomial.homogeneousComponent_isHomogeneous j P), MvPolynomial.aeval_def,
      MvPolynomial.eval₂_comp_left T.ι, inv_pow, inv_mul_eq_div, div_mul_cancel₀ _ (pow_ne_zero _ h_step_hyp_29840)]
  obtain ⟨j, f, hf, g, hg, artin_galois_eq_lem_6832, matrix_linear_eq_lem_5466, hgx, ha', hc⟩ := ha
  obtain ⟨P, hP⟩ := h_ne_zero_hyp_196 hf artin_galois_eq_lem_6832
  obtain ⟨Q, hQ⟩ := h_ne_zero_hyp_196 hg matrix_linear_eq_lem_5466
  have h_step_hyp_59754 : T.ev x (m.z (I 0) ^ j) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ h_step_hyp_21172
  have h_step_hyp_20682 : Val m.Γ x (MvPolynomial.eval₂Hom (linearRecurrenceDef_76 T) (fun l => linearRecurrenceDef_220 m (I 0) l) Q)
      (T.ev x g / T.ev x (m.z (I 0) ^ j)) :=
    ⟨j, g, hg, m.z (I 0) ^ j, linear_recurrence_mem_lem (polynomial_rings_exists_lem_56 _) j, matrix_linear_eq_lem_5466, by have h := abs_eq_lem_346 (m.matrix_linear_mem_lem_1776 (I 0)) j; rwa [one_mul] at h, h_step_hyp_59754,
      by rw [map_pow]; exact hQ, div_mul_cancel₀ _ h_step_hyp_59754⟩
  have h_step_hyp_48448 : MvPolynomial.eval₂Hom (linearRecurrenceDef_76 T) (fun l => linearRecurrenceDef_220 m (I 0) l) Q ≠ 0 := by
    intro h0; apply linear_recurrence_ne_zero_lem_40 hgx; rw [← hQ, h0, map_zero, zero_mul]
  have hinv : (MvPolynomial.eval₂Hom (linearRecurrenceDef_76 T) (fun l => linearRecurrenceDef_220 m (I 0) l) Q)⁻¹ ∈ linearRecurrenceDef_30 T m.Γ x :=
    ⟨_, linear_recurrence_eq_lem_294 h_step_hyp_20682 (div_ne_zero hgx h_step_hyp_59754)⟩
  have ha_mem : a ∈ linearRecurrenceDef_30 T m.Γ x := ⟨z, j, f, hf, g, hg, artin_galois_eq_lem_6832, matrix_linear_eq_lem_5466, hgx, ha', hc⟩
  have key : a * MvPolynomial.eval₂Hom (linearRecurrenceDef_76 T) (fun l => linearRecurrenceDef_220 m (I 0) l) Q =
      MvPolynomial.eval₂Hom (linearRecurrenceDef_76 T) (fun l => linearRecurrenceDef_220 m (I 0) l) P := T.φ.injective (by
    apply mul_right_cancel₀ (pow_ne_zero j h_step_hyp_29840)
    rw [map_mul, mul_assoc, hQ, hP, ha'])
  have hda : d i a = (d i (MvPolynomial.eval₂Hom (linearRecurrenceDef_76 T) (fun l => linearRecurrenceDef_220 m (I 0) l) P) -
      a * d i (MvPolynomial.eval₂Hom (linearRecurrenceDef_76 T) (fun l => linearRecurrenceDef_220 m (I 0) l) Q)) *
      (MvPolynomial.eval₂Hom (linearRecurrenceDef_76 T) (fun l => linearRecurrenceDef_220 m (I 0) l) Q)⁻¹ := by
    have h := congrArg (d i) key
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h
    rw [eq_mul_inv_iff_mul_eq₀ h_step_hyp_48448]
    linear_combination h
  show d i a ∈ linearRecurrenceDef_30 T m.Γ x
  rw [hda]
  exact (linearRecurrenceDef_30 T m.Γ x).mul_mem ((linearRecurrenceDef_30 T m.Γ x).sub_mem (hψ P).2 ((linearRecurrenceDef_30 T m.Γ x).mul_mem ha_mem (hψ Q).2)) hinv

end h_step_hyp_22356

theorem core_arithmetic_eq_lem_16654 : IsFinrankLogAbsExistsPred := by
  intro T
  refine ⟨linear_recurrence_ne_zero_lem_16 T, linear_recurrence_iff_lem_26 T, fun m n => ⟨fun hn x => ?_, fun c => ⟨fun D a => ?_,
    fun x hx i a z ha => linear_recurrence_exists_lem_94 m c x hx i a z ha⟩⟩⟩
  · subst hn; exact linear_recurrence_eq_lem_912 m x
  · obtain ⟨I, hn, t, d, ht⟩ := c
    subst hn
    exact sum_eq_lem_1132 rfl t d (fun i b => (ht b).2 i) D a

end PureShimura.MatrixLinearNs2048
