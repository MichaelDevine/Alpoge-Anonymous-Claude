module

public import Proofs.Polynomial.PolyAlgHomFinsetEq3

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
namespace AuxNs5143

open Polynomial IntermediateFieldPolyNs22 PolyPowerSeriesNs2 IntermediateFieldDerivationNs61 DerivationPolyNs2 PolyAlgHomNs2

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : AuxNs143 k K} {ι : Type} [DecidableEq ι]
  {P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι)} (Y : AuxNs447 P) (p : 𝓑.AuxNs73 ⊕ ι)

abbrev subalgebraDef_20 : Subalgebra P.L Y.E := aux_sym_5398 Y (aux_decl_927 Y p) (aux_lem_4086 Y p).isPrime

theorem power_series_ne_zero_lem_2 {s : auxDef_10237 Y} (hs : s ∉ aux_decl_927 Y p) :
    PowerSeries.constantCoeff (aux_decl_174 Y p s) ≠ 0 := by
  rw [power_series_eq_lem_33]
  exact fun h => hs ((aux_iff_lem_880 Y).2 h)

def aux_decl_84 (f : subalgebraDef_20 Y p) : auxDef_10237 Y := Classical.choose f.2

theorem aux_lem_25938 (f : subalgebraDef_20 Y p) : aux_decl_84 Y p f ∉ aux_decl_927 Y p := (Classical.choose_spec f.2).1

theorem aux_mem_lem_1876 (f : subalgebraDef_20 Y p) : (aux_decl_84 Y p f : Y.E) * f ∈ auxDef_10237 Y := (Classical.choose_spec f.2).2

def aux_sym_10313 (f : subalgebraDef_20 Y p) : PowerSeries P.L :=
  aux_decl_174 Y p ⟨_, aux_mem_lem_1876 Y p f⟩ * (aux_decl_174 Y p (aux_decl_84 Y p f))⁻¹

theorem aux_eq_lem_4625 (f : subalgebraDef_20 Y p) {s : auxDef_10237 Y}
    (aux_sym_9274 : (s : Y.E) * f ∈ auxDef_10237 Y) : aux_sym_10313 Y p f * aux_decl_174 Y p s = aux_decl_174 Y p ⟨_, aux_sym_9274⟩ := by
  set d := aux_decl_84 Y p f
  have hd := power_series_ne_zero_lem_2 Y p (aux_lem_25938 Y p f)
  have e : (⟨_, aux_mem_lem_1876 Y p f⟩ : auxDef_10237 Y) * s = ⟨_, aux_sym_9274⟩ * d := Subtype.ext (by push_cast; ring)
  have e' := congrArg (aux_decl_174 Y p) e
  rw [map_mul, map_mul] at e'
  calc aux_sym_10313 Y p f * aux_decl_174 Y p s
      = aux_decl_174 Y p ⟨_, aux_mem_lem_1876 Y p f⟩ * aux_decl_174 Y p s * (aux_decl_174 Y p d)⁻¹ := by rw [aux_sym_10313]; ring
    _ = aux_decl_174 Y p ⟨_, aux_sym_9274⟩ * (aux_decl_174 Y p d * (aux_decl_174 Y p d)⁻¹) := by rw [e']; ring
    _ = aux_decl_174 Y p ⟨_, aux_sym_9274⟩ := by rw [PowerSeries.mul_inv_cancel _ hd, mul_one]

theorem eq_of_power_series_lem_15 (f : subalgebraDef_20 Y p) {s : auxDef_10237 Y} (hs : s ∉ aux_decl_927 Y p)
    (aux_sym_9274 : (s : Y.E) * f ∈ auxDef_10237 Y) (z : PowerSeries P.L) (hz : z * aux_decl_174 Y p s = aux_decl_174 Y p ⟨_, aux_sym_9274⟩) :
    aux_sym_10313 Y p f = z := by
  have hs' := power_series_ne_zero_lem_2 Y p hs
  calc aux_sym_10313 Y p f = aux_sym_10313 Y p f * aux_decl_174 Y p s * (aux_decl_174 Y p s)⁻¹ := by
        rw [mul_assoc, PowerSeries.mul_inv_cancel _ hs', mul_one]
    _ = z := by rw [aux_eq_lem_4625 Y p f aux_sym_9274, ← hz, mul_assoc, PowerSeries.mul_inv_cancel _ hs', mul_one]

theorem aux_lem_366 : (1 : auxDef_10237 Y) ∉ aux_decl_927 Y p := by
  rw [aux_iff_lem_880, map_one]; exact one_ne_zero

theorem alg_hom_eq_lem_151 (c : P.L) : aux_sym_10313 Y p (algebraMap P.L (subalgebraDef_20 Y p) c) = algebraMap P.L _ c := by
  have aux_sym_9274 : ((1 : auxDef_10237 Y) : Y.E) * (algebraMap P.L (subalgebraDef_20 Y p) c : Y.E) ∈ auxDef_10237 Y := by
    rw [OneMemClass.coe_one, one_mul]; exact (auxDef_10237 Y).algebraMap_mem c
  refine eq_of_power_series_lem_15 Y p _ (aux_lem_366 Y p) aux_sym_9274 _ ?_
  rw [map_one, mul_one, ← AlgHom.commutes (aux_decl_174 Y p) c]
  congr 1
  refine Subtype.ext ?_
  change _ = ((1 : auxDef_10237 Y) : Y.E) * ((algebraMap P.L (subalgebraDef_20 Y p) c : subalgebraDef_20 Y p) : Y.E)
  rw [OneMemClass.coe_one, one_mul]
  rfl

theorem aux_lem_8078 (f g : subalgebraDef_20 Y p) : aux_decl_84 Y p f * aux_decl_84 Y p g ∉ aux_decl_927 Y p :=
  (aux_lem_4086 Y p).isPrime.mul_notMem (aux_lem_25938 Y p f) (aux_lem_25938 Y p g)

def powerSeriesAlgHomDef_2 : subalgebraDef_20 Y p →ₐ[P.L] PowerSeries P.L where
  toFun := aux_sym_10313 Y p
  map_one' := by simpa using alg_hom_eq_lem_151 Y p 1
  map_mul' f g := by
    have hm : ((aux_decl_84 Y p f * aux_decl_84 Y p g : auxDef_10237 Y) : Y.E) * ((f * g : subalgebraDef_20 Y p) : Y.E) =
        ((aux_decl_84 Y p f : Y.E) * f) * ((aux_decl_84 Y p g : Y.E) * g) := by push_cast; ring
    refine eq_of_power_series_lem_15 Y p (f * g) (aux_lem_8078 Y p f g) (hm ▸ mul_mem (aux_mem_lem_1876 Y p f)
      (aux_mem_lem_1876 Y p g)) _ ?_
    rw [map_mul, show aux_sym_10313 Y p f * aux_sym_10313 Y p g * (aux_decl_174 Y p (aux_decl_84 Y p f) * aux_decl_174 Y p (aux_decl_84 Y p g)) =
      (aux_sym_10313 Y p f * aux_decl_174 Y p (aux_decl_84 Y p f)) * (aux_sym_10313 Y p g * aux_decl_174 Y p (aux_decl_84 Y p g)) by ring,
      aux_eq_lem_4625 Y p f (aux_mem_lem_1876 Y p f),
      aux_eq_lem_4625 Y p g (aux_mem_lem_1876 Y p g), ← map_mul]
    congr 1
    exact Subtype.ext (by simp only [MulMemClass.coe_mul]; exact hm.symm)
  map_zero' := by simpa using alg_hom_eq_lem_151 Y p 0
  map_add' f g := by
    have hm : ((aux_decl_84 Y p f * aux_decl_84 Y p g : auxDef_10237 Y) : Y.E) * ((f + g : subalgebraDef_20 Y p) : Y.E) =
        (aux_decl_84 Y p g : Y.E) * ((aux_decl_84 Y p f : Y.E) * f) + (aux_decl_84 Y p f : Y.E) * ((aux_decl_84 Y p g : Y.E) * g) := by
      push_cast; ring
    have hmem : (aux_decl_84 Y p g : Y.E) * ((aux_decl_84 Y p f : Y.E) * f) + (aux_decl_84 Y p f : Y.E) * ((aux_decl_84 Y p g : Y.E) * g)
        ∈ auxDef_10237 Y :=
      add_mem (mul_mem (aux_decl_84 Y p g).2 (aux_mem_lem_1876 Y p f)) (mul_mem (aux_decl_84 Y p f).2 (aux_mem_lem_1876 Y p g))
    refine eq_of_power_series_lem_15 Y p (f + g) (aux_lem_8078 Y p f g) (hm ▸ hmem) _ ?_
    rw [map_mul, add_mul, show aux_sym_10313 Y p f * (aux_decl_174 Y p (aux_decl_84 Y p f) * aux_decl_174 Y p (aux_decl_84 Y p g)) =
      (aux_sym_10313 Y p f * aux_decl_174 Y p (aux_decl_84 Y p f)) * aux_decl_174 Y p (aux_decl_84 Y p g) by ring,
      show aux_sym_10313 Y p g * (aux_decl_174 Y p (aux_decl_84 Y p f) * aux_decl_174 Y p (aux_decl_84 Y p g)) =
      (aux_sym_10313 Y p g * aux_decl_174 Y p (aux_decl_84 Y p g)) * aux_decl_174 Y p (aux_decl_84 Y p f) by ring,
      aux_eq_lem_4625 Y p f (aux_mem_lem_1876 Y p f),
      aux_eq_lem_4625 Y p g (aux_mem_lem_1876 Y p g), ← map_mul, ← map_mul, ← map_add]
    congr 1
    exact Subtype.ext (by simp only [MulMemClass.coe_mul, AddMemClass.coe_add]; ring)
  commutes' c := alg_hom_eq_lem_151 Y p c

theorem aux_eq_lem_5107 {f : Y.E} (hf : f ∈ auxDef_10237 Y) :
    aux_sym_10313 Y p ⟨f, aux_mem_lem_2205 Y _ hf⟩ = aux_decl_174 Y p ⟨f, hf⟩ := by
  have aux_sym_9274 : ((1 : auxDef_10237 Y) : Y.E) * f ∈ auxDef_10237 Y := by rw [OneMemClass.coe_one, one_mul]; exact hf
  refine eq_of_power_series_lem_15 Y p _ (aux_lem_366 Y p) aux_sym_9274 _ ?_
  rw [map_one, mul_one]
  congr 1
  exact Subtype.ext (by change f = ((1 : auxDef_10237 Y) : Y.E) * f; rw [OneMemClass.coe_one, one_mul])

theorem power_series_eq_lem_31 : aux_sym_10313 Y p ⟨_, aux_mem_lem_2205 Y _ (aux_sym_5673 Y p)⟩ = PowerSeries.X := by
  rw [aux_eq_lem_5107 Y p (aux_sym_5673 Y p)]
  have e : (⟨Y.aux_sym_350 p, aux_sym_5673 Y p⟩ : auxDef_10237 Y) = ⟨_, aux_sym_8037 Y (X - C (P.x p 𝓑.t))⟩ :=
    Subtype.ext (aeval_eq_lem_103 Y p)
  rw [e, PolyPowerSeriesNs2.aux_decl_174, aeval_eq_of_poly_lem_61, DerivationPolyNs.power_series_eq_lem_4 𝓑.D (P.x p) 𝓑.fld_969]
  simp

theorem power_series_coeff_lem_7 (l : Fin (𝓑.m + 1)) (n : ℕ) :
    PowerSeries.coeff n (aux_sym_10313 Y p ⟨_, aux_mem_lem_2205 Y _ (aux_mem_lem_505 Y l)⟩) =
      ((n.factorial : ℚ)⁻¹) • P.x p (𝓑.D^[n] (𝓑.ω l)) := by
  rw [aux_eq_lem_5107 Y p (aux_mem_lem_505 Y l), PolyPowerSeriesNs2.aux_decl_174, aux_eq_lem_3029, DerivationPolyNs.aux_eq_lem_8549, DerivationPolyNs.coeff_eq_lem_140]

theorem aux_lem_25047 : (⟨_, aux_mem_lem_1339 Y p⟩ : auxDef_10237 Y) ∉ aux_decl_927 Y p := by
  rw [aux_iff_lem_880, aux_eq_lem_12828]; exact one_ne_zero

theorem mem_of_power_series_lem_2 (f : subalgebraDef_20 Y p) (h : PowerSeries.constantCoeff (aux_sym_10313 Y p f) = 0) :
    (f : Y.E) / Y.aux_sym_350 p ∈ subalgebraDef_20 Y p := by
  have hn : aux_sym_42 Y p ⟨_, aux_mem_lem_1876 Y p f⟩ = 0 := by
    have := congrArg PowerSeries.constantCoeff (aux_eq_lem_4625 Y p f (aux_mem_lem_1876 Y p f))
    rw [map_mul, h, zero_mul, power_series_eq_lem_33] at this
    exact this.symm
  obtain ⟨c, hc, hce⟩ := alg_hom_eq_lem_148 Y p ⟨_, aux_mem_lem_1876 Y p f⟩
  rw [hn, map_zero, zero_mul, sub_zero] at hce
  have h_step_27828 : (aux_decl_84 Y p f : Y.E) * f * auxDef_4668 Y p = Y.aux_sym_350 p * c := hce
  have hs : aux_decl_84 Y p f * ⟨auxDef_4668 Y p, aux_mem_lem_1339 Y p⟩ ∉ aux_decl_927 Y p :=
    (aux_lem_4086 Y p).isPrime.mul_notMem (aux_lem_25938 Y p f) (aux_lem_25047 Y p)
  have hm : (aux_decl_84 Y p f : Y.E) * auxDef_4668 Y p * (f / Y.aux_sym_350 p) ∈ auxDef_10237 Y := by
    rw [show (aux_decl_84 Y p f : Y.E) * auxDef_4668 Y p * (f / Y.aux_sym_350 p) =
      (aux_decl_84 Y p f : Y.E) * f * auxDef_4668 Y p / Y.aux_sym_350 p by ring, h_step_27828, mul_div_cancel_left₀ _ (aux_ne_zero_lem_266 Y p)]
    exact hc
  exact ⟨_, hs, hm⟩

theorem aux_mem_lem_158 : Y.kernel p - (Y.aux_sym_350 p)⁻¹ ∈ subalgebraDef_20 Y p := by
  obtain ⟨c, hc, hce⟩ := alg_hom_eq_lem_148 Y p ⟨_, aux_mem_lem_1339 Y p⟩
  rw [aux_eq_lem_12828, map_one, one_mul] at hce
  refine ⟨⟨_, aux_mem_lem_1339 Y p⟩, aux_lem_25047 Y p, ?_⟩
  change auxDef_4668 Y p * (Y.kernel p - (Y.aux_sym_350 p)⁻¹) ∈ auxDef_10237 Y
  rw [aux_lem_31475, show auxDef_4668 Y p * (auxDef_4668 Y p / Y.aux_sym_350 p - (Y.aux_sym_350 p)⁻¹) =
    (auxDef_4668 Y p * auxDef_4668 Y p - auxDef_4668 Y p) / Y.aux_sym_350 p by ring, hce, mul_div_cancel_left₀ _ (aux_ne_zero_lem_266 Y p)]
  exact hc

theorem mem_of_ideal_lem_59 {𝔪 : Ideal (auxDef_10237 Y)} (h_step_53203 : 𝔪.IsMaximal) (aux_sym_8036 : 𝔪 ≠ aux_decl_927 Y p) :
    Y.kernel p ∈ aux_sym_5398 Y 𝔪 h_step_53203.isPrime := by
  obtain ⟨b, hb, aux_sym_4348⟩ := SetLike.not_le_iff_exists.1 fun hle =>
    aux_sym_8036 ((aux_lem_4086 Y p).eq_of_le h_step_53203.ne_top hle).symm
  obtain ⟨c, hc, hce⟩ := alg_hom_eq_lem_148 Y p b
  rw [(aux_iff_lem_880 Y).1 hb, map_zero, zero_mul, sub_zero] at hce
  refine ⟨b, aux_sym_4348, ?_⟩
  rw [aux_lem_31475, mul_div_assoc', hce, mul_div_cancel_left₀ _ (aux_ne_zero_lem_266 Y p)]
  exact hc

theorem aux_mem_lem_974 {p' : 𝓑.AuxNs73 ⊕ ι} (h : p ≠ p') : (Y.aux_sym_350 p')⁻¹ ∈ subalgebraDef_20 Y p := by
  refine ⟨⟨_, aux_sym_5673 Y p'⟩, ?_, ?_⟩
  · rw [aux_iff_lem_880, aux_eq_lem_11506]
    exact sub_ne_zero.2 (aux_ne_lem_18 h)
  · change Y.aux_sym_350 p' * (Y.aux_sym_350 p')⁻¹ ∈ auxDef_10237 Y
    rw [mul_inv_cancel₀ (aux_ne_zero_lem_266 Y p')]
    exact one_mem _

theorem aux_mem_lem_2143 {f : Y.E} (hf : f ∈ auxDef_10237 Y) : f ∈ subalgebraDef_20 Y p :=
  aux_mem_lem_2205 Y _ hf

def aux_sym_7738 : AuxNs2209 Y where
  Λ := Option {𝔪 : Ideal (auxDef_10237 Y) // 𝔪.IsMaximal}
  O v := v.elim (polySubalgebraAevalDef Y) fun 𝔪 => aux_sym_5398 Y 𝔪.1 𝔪.2.isPrime
  pt := ⟨fun p => some ⟨aux_decl_927 Y p, aux_lem_4086 Y p⟩, fun p q h =>
    aux_injective_lem_264 Y (congrArg Subtype.val (Option.some_injective _ h))⟩
  inf := none
  aux_sym_7459 _ := Option.some_ne_none _
  const f hf := by
    have hB := mem_of_ideal_lem_60 Y fun 𝔪 h_step_53203 => hf (some ⟨𝔪, h_step_53203⟩)
    exact alg_hom_eq_of_sum_lem Y 0 hB (by simpa using hf none)
  aux_sym_940 j v f hf := by
    cases v with
    | none => exact aux_mem_lem_1264 Y j hf
    | some 𝔪 => exact mem_of_ideal_lem_35 Y j 𝔪.2.isPrime hf
  fld_1873 p v aux_sym_6589 hinf := by
    cases v with
    | none => exact absurd rfl hinf
    | some 𝔪 => exact mem_of_ideal_lem_59 Y p 𝔪.2 fun h => aux_sym_6589 (by congr 1; exact Subtype.ext h)
  fld_2741 p := aux_mem_lem_158 Y p
  sum_fld_6 r := sum_iff_lem_5 Y r
  inf_split r h hh hsum :=
    alg_hom_eq_of_sum_lem Y r (mem_of_ideal_lem_60 Y fun 𝔪 h_step_53203 => hh (some ⟨𝔪, h_step_53203⟩) (Option.some_ne_none _)) hsum
  aux_sym_5695 p := powerSeriesAlgHomDef_2 Y p
  fld_1275 p := aux_ne_zero_lem_266 Y p
  aux_sym_5673 p := aux_mem_lem_2143 Y p (aux_sym_5673 Y p)
  inv_mem _ _ h := aux_mem_lem_974 Y _ h
  aux_sym_6496 p l := aux_mem_lem_2143 Y p (aux_mem_lem_505 Y l)
  power_series_fld p := power_series_eq_lem_31 Y p
  power_series_coeff_fld p l n := power_series_coeff_lem_7 Y p l n
  div_mem p f hf := mem_of_power_series_lem_2 Y p f hf

end AuxNs5143

theorem aux_lem_22607 : AuxNs5143 := fun _ _ _ _ _ _ _ _ _ _ Y => ⟨AuxNs5143.aux_sym_7738 Y⟩

end AuxNs3019.AuxNs6255
