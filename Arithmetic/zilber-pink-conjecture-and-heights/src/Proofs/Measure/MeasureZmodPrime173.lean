module
public import Proofs.Measure.MeasureMatrixDet37
public import Proofs.Measure.MeasureIntegrableIntegral115
public import Proofs.Measure.MeasureZmodPrime155
public import Proofs.Measure.MeasureIntegralMatrix19

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : aux_sym_1797 → ZMod (p ^ n)}

def nnrealDef_125 (a c : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0
  | 0 => a 0
  | m + 1 => fun μ => min (a (m + 1) μ) ((a (m + 1) μ + c m μ) / 2)

def nnrealDef_162 (a c : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun m μ => max (c m μ) ((a (m + 1) μ + c m μ) / 2)

def primeNnrealFinsetDef (p n : ℕ) [Fact p.Prime] (a c : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a (m + 1) - c m)) (aux_sym_9833.aux_sym_23 p (a (m + 1) - c m))

private theorem aux_lem_4729 (ha : AuxNs5949 (n + 1) a) (hc : AuxNs5949 n c) : AuxNs5949 (n + 1) (nnrealDef_125 a c) := by
  obtain ⟨aux_sym_9440, ⟨A, hA⟩, aux_sym_1895, aux_sym_3384⟩ := ha
  obtain ⟨aux_sym_9701, -, ac, zc⟩ := hc
  refine ⟨fun m => ?_, ⟨A, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · cases m with
    | zero => exact aux_sym_9440 0
    | succ m => exact (aux_sym_9440 (m + 1)).min (((aux_sym_9440 (m + 1)).add (aux_sym_9701 m)).div_const 2)
  · cases m with
    | zero => exact hA 0 μ
    | succ m => exact (min_le_left _ _).trans (hA (m + 1) μ)
  · cases m with
    | zero => exact (min_le_left _ _).trans (aux_sym_1895 0 μ)
    | succ m =>
      exact min_le_min (aux_sym_1895 (m + 1) μ) (by gcongr; exacts [aux_sym_1895 (m + 1) μ, ac m μ])
  · cases m with
    | zero => omega
    | succ m =>
      funext μ
      simp [nnrealDef_125, aux_sym_3384 (m + 1) hm]

private theorem aux_lem_2786 (ha : AuxNs5949 (n + 1) a) (hc : AuxNs5949 n c) : AuxNs5949 (n + 1) (nnrealDef_162 a c) := by
  obtain ⟨aux_sym_9440, ⟨A, hA⟩, aux_sym_1895, aux_sym_3384⟩ := ha
  obtain ⟨aux_sym_9701, ⟨C, hC⟩, ac, zc⟩ := hc
  refine ⟨fun m => (aux_sym_9701 m).max (((aux_sym_9440 (m + 1)).add (aux_sym_9701 m)).div_const 2), ⟨A + C, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · refine max_le ((hC m μ).trans le_add_self) ?_
    calc (a (m + 1) μ + c m μ) / 2 ≤ a (m + 1) μ + c m μ := half_le_self (by positivity)
      _ ≤ A + C := add_le_add (hA _ μ) (hC m μ)
  · exact max_le_max (ac m μ) (by gcongr; exacts [aux_sym_1895 (m + 1) μ, ac m μ])
  · funext μ
    simp [nnrealDef_162, zc m (by omega), aux_sym_3384 (m + 1) (by omega)]

private theorem le_of_nnreal_lem_180 (a c : ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) : nnrealDef_125 a c (m + 1) μ ≤ nnrealDef_162 a c m μ :=
  (min_le_right _ _).trans (le_max_right _ _)

variable {E₁ E₂ : aux_sym_1797 → ZMod (p ^ (n + 1))}

private theorem aux_eq_lem_13363 (ha : AuxNs5949 (n + 1) a) (hc : AuxNs5949 n c) :
    aux_sym_6029 p (n + 1) a (nnrealDef_125 a c) + aux_sym_6029 p (n + 1) c (nnrealDef_162 a c) = primeNnrealFinsetDef p n a c / 2 := by
  have key : ∀ m, aux_decl_804 p (aux_sym_9833.aux_sym_23 p (a (m + 1))) (aux_sym_9833.aux_sym_23 p (nnrealDef_125 a c (m + 1))) =
      integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a (m + 1) - c m)) (aux_sym_9833.aux_sym_23 p (a (m + 1) - c m)) / 4 ∧
      aux_decl_804 p (aux_sym_9833.aux_sym_23 p (c m)) (aux_sym_9833.aux_sym_23 p (nnrealDef_162 a c m)) =
      integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a (m + 1) - c m)) (aux_sym_9833.aux_sym_23 p (a (m + 1) - c m)) / 4 := by
    intro m
    constructor
    · simp only [aux_decl_804, integralPrimeNnrealDef]
      rw [← integral_div]
      congr 1
      funext μ
      by_cases h : μ ∈ aux_decl_165 p
      · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem h, Pi.sub_apply, nnrealDef_125]
        rw [MeasureZmodNs46.nnreal_eq_lem_17]
        ring
      · simp [aux_sym_9833.aux_sym_23, h]
    · simp only [aux_decl_804, integralPrimeNnrealDef]
      rw [← integral_div]
      congr 1
      funext μ
      by_cases h : μ ∈ aux_decl_165 p
      · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem h, Pi.sub_apply, nnrealDef_162]
        rw [MeasureZmodNs46.nnreal_eq_lem_54]
        ring
      · simp [aux_sym_9833.aux_sym_23, h]
  have h0 : aux_decl_804 p (aux_sym_9833.aux_sym_23 p (a 0)) (aux_sym_9833.aux_sym_23 p (nnrealDef_125 a c 0)) = 0 := by
    simp [nnrealDef_125, aux_decl_804]
  have hn : aux_decl_804 p (aux_sym_9833.aux_sym_23 p (c n)) (aux_sym_9833.aux_sym_23 p (nnrealDef_162 a c n)) = 0 := by
    have h1 : c n = 0 := hc.2.2.2 n le_rfl
    have h2 : a (n + 1) = 0 := ha.2.2.2 (n + 1) le_rfl
    have h3 : nnrealDef_162 a c n = 0 := by
      funext μ
      simp [nnrealDef_162, h1, h2]
    simp [aux_decl_804, h1, h3, aux_sym_9833.aux_sym_23]
  unfold aux_sym_6029 primeNnrealFinsetDef
  rw [Finset.sum_range_succ', Finset.sum_range_succ, h0, hn, add_zero, add_zero, ← Finset.sum_add_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [(key m).1, (key m).2]
  ring

private theorem zmod_lem_86 (ha : AuxNs5949 (n + 1) a) (hc : AuxNs5949 n c) (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    zmodPrimeNnrealDef_6 S (n + 1) (nnrealDef_125 a c) (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂
        zmodPrimeNnrealDef_6 S (n + 1) (nnrealDef_162 a c) E₂ =
      zmodPrimeNnrealDef_6 S (n + 1) (nnrealDef_125 a c) E₁ ⊞₂ zmodPrimeNnrealDef_6 S (n + 1) (nnrealDef_162 a c) E₂ := by
  have h := zmod_lem_72 S (aux_lem_4729 ha hc) (aux_lem_2786 ha hc) 1
    (fun m μ _ => by simpa using le_of_nnreal_lem_180 a c m μ) β (κ : ZMod (p ^ (n + 1))) hE
  simpa using h

private theorem zmod_dist_eq_lem (ha : AuxNs5949 (n + 1) a) (hc : AuxNs5949 n c) (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    dist (zmodPrimeNnrealDef_6 S (n + 1) a E₁ ⊞₂ zmodPrimeNnrealDef_6 S (n + 1) c E₂)
        (zmodPrimeNnrealDef_6 S (n + 1) (nnrealDef_125 a c) E₁ ⊞₂ zmodPrimeNnrealDef_6 S (n + 1) (nnrealDef_162 a c) E₂) ^ 2 = primeNnrealFinsetDef p n a c / 2 ∧
      dist (zmodPrimeNnrealDef_6 S (n + 1) a (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂ zmodPrimeNnrealDef_6 S (n + 1) c E₂)
        (zmodPrimeNnrealDef_6 S (n + 1) (nnrealDef_125 a c) E₁ ⊞₂ zmodPrimeNnrealDef_6 S (n + 1) (nnrealDef_162 a c) E₂) ^ 2 = primeNnrealFinsetDef p n a c / 2 := by
  have hc1 := MeasureZmodNs46.of_nnreal_lem_328 hc (Nat.le_succ n)
  have hA := aux_lem_4729 ha hc
  have hC := aux_lem_2786 ha hc
  constructor
  · rw [MeasureZmodNs46.dist_of_zmod_nnreal_lem S ha hA hc1 hC hE, aux_eq_lem_13363 ha hc]
  · rw [← zmod_lem_86 S ha hc hE β κ,
      MeasureZmodNs46.dist_of_zmod_nnreal_lem S ha hA hc1 hC (AuxNs4970.aux_lem_15142 hE β _), aux_eq_lem_13363 ha hc]

private theorem zmod_dist_le_lem_11 (ha : AuxNs5949 (n + 1) a) (hc : AuxNs5949 n c) (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    2 * primeNnrealFinsetDef p n a c ≤
      dist (zmodPrimeNnrealDef_6 S (n + 1) a E₁ ⊞₂ zmodPrimeNnrealDef_6 S (n + 1) c E₂)
        (zmodPrimeNnrealDef_6 S (n + 1) a (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂ zmodPrimeNnrealDef_6 S (n + 1) c E₂) ^ 2 := by
  unfold primeNnrealFinsetDef
  exact aux_sym_9833.AuxNs1899.zmod_dist_le_lem_27 S ha hc hE β κ

theorem zmod_lem_74 (ha : AuxNs5949 (n + 1) a) (hc : AuxNs5949 n c) (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    mid (zmodPrimeNnrealDef_6 S (n + 1) a E₁ ⊞₂ zmodPrimeNnrealDef_6 S (n + 1) c E₂)
        (zmodPrimeNnrealDef_6 S (n + 1) a (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂ zmodPrimeNnrealDef_6 S (n + 1) c E₂) =
      zmodPrimeNnrealDef_6 S (n + 1) (nnrealDef_125 a c) E₁ ⊞₂ zmodPrimeNnrealDef_6 S (n + 1) (nnrealDef_162 a c) E₂ := by
  have h := zmod_dist_eq_lem S ha hc hE β κ
  exact MeasureZmodNs46.eq_of_dist_lem_2 h.1 h.2 (zmod_dist_le_lem_11 S ha hc hE β κ)

private def aux_sym_942 (n : ℕ) (f : ZMod (p ^ n)) (t : ZMod p) : ZMod (p ^ (n + 1)) :=
  ((f.val + p ^ n * t.val : ℕ) : ZMod (p ^ (n + 1)))

private theorem lt_of_zmod_lem (n : ℕ) (f : ZMod (p ^ n)) (t : ZMod p) : f.val + p ^ n * t.val < p ^ (n + 1) := by
  have hf : f.val < p ^ n := ZMod.val_lt f
  have ht : t.val < p := ZMod.val_lt t
  calc f.val + p ^ n * t.val < p ^ n + p ^ n * t.val := by omega
    _ = p ^ n * (t.val + 1) := by ring
    _ ≤ p ^ n * p := Nat.mul_le_mul_left _ ht
    _ = p ^ (n + 1) := (pow_succ p n).symm

private theorem eq_of_zmod_lem_147 (n : ℕ) (f : ZMod (p ^ n)) (t : ZMod p) :
    (aux_sym_942 n f t).val = f.val + p ^ n * t.val :=
  ZMod.val_cast_of_lt (lt_of_zmod_lem n f t)

private theorem eq_of_zmod_lem_186 (n : ℕ) {f f' : ZMod (p ^ n)} {t t' : ZMod p} (h : aux_sym_942 n f t = aux_sym_942 n f' t') :
    f = f' ∧ t = t' := by
  have aux_sym_6589 := congrArg ZMod.val h
  rw [eq_of_zmod_lem_147, eq_of_zmod_lem_147] at aux_sym_6589
  have hf : f.val < p ^ n := ZMod.val_lt f
  have hf' : f'.val < p ^ n := ZMod.val_lt f'
  have hp : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have h1 : f.val = f'.val := by
    have := congrArg (· % p ^ n) aux_sym_6589
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf, Nat.mod_eq_of_lt hf'] at this
    exact this
  have h2 : t.val = t'.val := by
    have := congrArg (· / p ^ n) aux_sym_6589
    simp only [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hf, Nat.div_eq_of_lt hf', zero_add] at this
    exact this
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

private theorem eq_of_zmod_lem_195 (n : ℕ) (f : ZMod (p ^ n)) (t : ZMod p) : aux_sym_27 p n (aux_sym_942 n f t) = f := by
  unfold aux_sym_27
  rw [eq_of_zmod_lem_147, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

private def zmodDef_162 (n : ℕ) (x : (ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ZMod p)) :
    ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) :=
  (aux_sym_942 n x.1.1 x.2.1, aux_sym_942 n x.1.2 x.2.2)

private theorem aux_bijective_lem_20 (n : ℕ) : Function.Bijective (zmodDef_162 (p := p) n) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h => ?_, ?_⟩
  · obtain ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ := x
    obtain ⟨⟨c₁, c₂⟩, ⟨d₁, d₂⟩⟩ := y
    simp only [zmodDef_162, Prod.mk.injEq] at h
    obtain ⟨e₁, e₂⟩ := eq_of_zmod_lem_186 n h.1
    obtain ⟨e₃, e₄⟩ := eq_of_zmod_lem_186 n h.2
    subst e₁ e₂ e₃ e₄
    rfl
  · simp only [Fintype.card_prod, ZMod.card]
    ring

private theorem aux_lem_477 {F₁ F₂ : aux_sym_1797 → ZMod (p ^ n)} (hF : AuxNs2909 (aux_sym_352 F₁ F₂)) :
    ∃ E₁ E₂ : aux_sym_1797 → ZMod (p ^ (n + 1)), AuxNs2909 (aux_sym_352 E₁ E₂) ∧ aux_sym_27 p n ∘ E₁ = F₁ ∧ aux_sym_27 p n ∘ E₂ = F₂ := by
  obtain ⟨T, hT, hi⟩ := aux_lem_9289 (ZMod p × ZMod p) hF.1
  have hX : AuxNs2909 (aux_sym_352 (aux_sym_352 F₁ F₂) T) := aux_sym_3104.2 ⟨hF, hT, hi.symm⟩
  have hU := aux_sym_1069.aux_lem_17925 hX (Equiv.ofBijective _ (aux_bijective_lem_20 (p := p) n))
  refine ⟨fun ω => aux_sym_942 n (F₁ ω) (T ω).1, fun ω => aux_sym_942 n (F₂ ω) (T ω).2, hU, ?_, ?_⟩
  · funext ω
    exact eq_of_zmod_lem_195 n _ _
  · funext ω
    exact eq_of_zmod_lem_195 n _ _

private theorem aux_lem_2238 (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) : AuxNs5949 n (nnrealDef_125 a c) := by
  obtain ⟨aux_sym_9440, ⟨A, hA⟩, aux_sym_1895, aux_sym_3384⟩ := ha
  obtain ⟨aux_sym_9701, -, ac, zc⟩ := hc
  refine ⟨fun m => ?_, ⟨A, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · cases m with
    | zero => exact aux_sym_9440 0
    | succ m => exact (aux_sym_9440 (m + 1)).min (((aux_sym_9440 (m + 1)).add (aux_sym_9701 m)).div_const 2)
  · cases m with
    | zero => exact hA 0 μ
    | succ m => exact (min_le_left _ _).trans (hA (m + 1) μ)
  · cases m with
    | zero => exact (min_le_left _ _).trans (aux_sym_1895 0 μ)
    | succ m =>
      exact min_le_min (aux_sym_1895 (m + 1) μ) (by gcongr; exacts [aux_sym_1895 (m + 1) μ, ac m μ])
  · cases m with
    | zero => exact aux_sym_3384 0 hm
    | succ m =>
      funext μ
      simp [nnrealDef_125, aux_sym_3384 (m + 1) hm]

private theorem aux_lem_13815 (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) : AuxNs5949 n (nnrealDef_162 a c) := by
  obtain ⟨aux_sym_9440, ⟨A, hA⟩, aux_sym_1895, aux_sym_3384⟩ := ha
  obtain ⟨aux_sym_9701, ⟨C, hC⟩, ac, zc⟩ := hc
  refine ⟨fun m => (aux_sym_9701 m).max (((aux_sym_9440 (m + 1)).add (aux_sym_9701 m)).div_const 2), ⟨A + C, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · refine max_le ((hC m μ).trans le_add_self) ?_
    calc (a (m + 1) μ + c m μ) / 2 ≤ a (m + 1) μ + c m μ := half_le_self (by positivity)
      _ ≤ A + C := add_le_add (hA _ μ) (hC m μ)
  · exact max_le_max (ac m μ) (by gcongr; exacts [aux_sym_1895 (m + 1) μ, ac m μ])
  · funext μ
    simp [nnrealDef_162, zc m hm, aux_sym_3384 (m + 1) (by omega)]

private theorem eq_of_zmod_nnreal_lem_56 {x : ℕ → ℝ → ℝ≥0} (hx : AuxNs5949 n x) {L : aux_sym_1797 → ZMod (p ^ (n + 1))} (hL : AuxNs2909 L)
    {F : aux_sym_1797 → ZMod (p ^ n)} (hF : aux_sym_27 p n ∘ L = F) : zmodPrimeNnrealDef_6 S (n + 1) x L = zmodPrimeNnrealDef_6 S n x F := by
  rw [(aux_eq_lem_12799 S hx (Nat.le_succ n) hL).2, hF]

theorem zmod_lem_8 {F₁ F₂ : aux_sym_1797 → ZMod (p ^ n)} (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) (hF : AuxNs2909 (aux_sym_352 F₁ F₂))
    (β κ : (ZMod (p ^ n))ˣ) :
    mid (zmodPrimeNnrealDef_6 S n a F₁ ⊞₂ zmodPrimeNnrealDef_6 S n c F₂)
        (zmodPrimeNnrealDef_6 S n a (fun ω => β * F₁ ω + (p : ZMod (p ^ n)) * κ * F₂ ω) ⊞₂ zmodPrimeNnrealDef_6 S n c F₂) =
      zmodPrimeNnrealDef_6 S n (nnrealDef_125 a c) F₁ ⊞₂ zmodPrimeNnrealDef_6 S n (nnrealDef_162 a c) F₂ := by
  obtain ⟨E₁, E₂, hE, h₁, h₂⟩ := aux_lem_477 hF
  have hd : p ^ n ∣ p ^ (n + 1) := pow_dvd_pow p (Nat.le_succ n)
  obtain ⟨β', hβ⟩ := ZMod.unitsMap_surjective hd β
  obtain ⟨κ', hκ⟩ := ZMod.unitsMap_surjective hd κ
  have hr : ∀ y : ZMod (p ^ (n + 1)), aux_sym_27 p n y = ZMod.castHom hd (ZMod (p ^ n)) y :=
    fun y => zmod_eq_lem_170 (Nat.le_succ n) y
  have hβ' : aux_sym_27 p n (β' : ZMod (p ^ (n + 1))) = β := by
    rw [hr, ← hβ, ZMod.unitsMap_val]; rfl
  have hκ' : aux_sym_27 p n (κ' : ZMod (p ^ (n + 1))) = κ := by
    rw [hr, ← hκ, ZMod.unitsMap_val]; rfl
  have hp' : aux_sym_27 p n ((p : ℕ) : ZMod (p ^ (n + 1))) = ((p : ℕ) : ZMod (p ^ n)) := by
    rw [hr, map_natCast]
  have h_step_45126 : aux_sym_27 p n ∘ (fun ω => (β' : ZMod (p ^ (n + 1))) * E₁ ω + (p : ZMod (p ^ (n + 1))) * (κ' : ZMod (p ^ (n + 1))) * E₂ ω) =
      fun ω => (β : ZMod (p ^ n)) * F₁ ω + (p : ZMod (p ^ n)) * (κ : ZMod (p ^ n)) * F₂ ω := by
    funext ω
    have e₁ : aux_sym_27 p n (E₁ ω) = F₁ ω := congrFun h₁ ω
    have e₂ : aux_sym_27 p n (E₂ ω) = F₂ ω := congrFun h₂ ω
    simp only [Function.comp_apply]
    rw [aux_sym_3771 (Nat.le_succ n), aux_sym_6601 (Nat.le_succ n), aux_sym_6601 (Nat.le_succ n), aux_sym_6601 (Nat.le_succ n),
      hβ', hκ', hp', e₁, e₂]
  have hA := aux_lem_2238 ha hc
  have hC := aux_lem_13815 ha hc
  have hs := (AuxNs4970.aux_lem_15142 hE β' ((p : ZMod (p ^ (n + 1))) * (κ' : ZMod (p ^ (n + 1))))).aux_decl_90
  have h := zmod_lem_74 S (MeasureZmodNs46.of_nnreal_lem_328 ha (Nat.le_succ n)) hc hE β' κ'
  rw [eq_of_zmod_nnreal_lem_56 S ha hE.aux_decl_90 h₁, eq_of_zmod_nnreal_lem_56 S hc hE.snd h₂, eq_of_zmod_nnreal_lem_56 S hA hE.aux_decl_90 h₁,
    eq_of_zmod_nnreal_lem_56 S hC hE.snd h₂] at h
  rw [eq_of_zmod_nnreal_lem_56 S ha (by simpa only [mul_assoc] using hs) h_step_45126] at h
  exact h

end aux_sym_9833.Cone
