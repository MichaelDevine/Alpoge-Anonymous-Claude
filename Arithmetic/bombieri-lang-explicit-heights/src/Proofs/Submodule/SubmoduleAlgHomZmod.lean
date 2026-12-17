module

public import Proofs.Measure.MeasurePrimeFilter6
public import Proofs.Matrix.MatrixPrimeNnrealEq
public import Proofs.Submodule.SubmoduleZmodPrime2

@[expose] public section

open scoped NNReal OnePoint
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs6353
open aux_sym_10020 aux_sym_4249.aux_sym_1256
variable {p m : ℕ} [Fact p.Prime] {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} (X : AuxNs2134 m Ω κ) {a b : ℕ} (h : a ≠ b)

abbrev aux_sym_5601 (a b : ℕ) : AuxNs5727 Ω := X.aux_decl_439 (aux_sym_4640 a b)
abbrev AuxNs3026 (a b : ℕ) (s : ZMod (p ^ (m + 1))) : Ω.F := X.ζ (aux_sym_4184 0 a b s)
abbrev aux_sym_8 (a b : ℕ) (s : OnePoint (aux_sym_7932 p)) : Ω.F := auxDef_13127 (X.aux_sym_1545 a) (AuxNs3026 X a b 1) s
abbrev aux_sym_106 (a b : ℕ) (s : OnePoint (aux_sym_7932 p)) : Ω.F := aux_decl_602 (X.ζ (aux_sym_251 (aux_sym_253 a))) (AuxNs3026 X a b 1) (X.ζ (aux_sym_251 (aux_sym_253 b))) s

omit [Fact p.Prime] in
theorem aux_lem_27813 (v : aux_sym_7019 p m) : AuxNs3625 (aux_sym_251 v) := .inl (Submodule.fg_span_singleton v)
theorem aux_eq_zero_lem_1810 (a : ℕ) (c : ℝ) : (X.aux_sym_1545 a).up.aux_decl_3 {c} = 0 := by
  rw [X.aux_eq_lem_13061, X.aux_eq_lem_16225 (a := a) Finsupp.single_eq_same, X.aux_sym_6054]

include h
theorem aux_eq_lem_9713 : (aux_sym_5601 X a b).up = X.ζ (.span _ {aux_sym_253 a, aux_sym_253 b}) := by rw [(X.eq_of_finset_lem_279 _ (finset_eq_lem_101 h)).1, aux_eq_lem_7465 h]
theorem of_zmod_lem_172 (s : ZMod (p ^ (m + 1))) : (aux_sym_5601 X a b).AuxNs5301 (AuxNs3026 X a b s) :=
  X.aux_lem_28082 (.inl (of_zmod_lem_187 0 s)) (aux_lem_14350 ((le_of_zmod_lem_59 0 s).trans (aux_eq_lem_7465 h).ge))
theorem aux_lem_31453 (s : OnePoint (aux_sym_7932 p)) : (aux_sym_5601 X a b).AuxNs5301 (aux_sym_8 X a b s) :=
  aux_lem_26530 (X.aux_lem_31164 _ _).1 (of_zmod_lem_172 X h 1) (X.aux_lem_31164 _ _).2 s

theorem aux_eq_lem_3917 : (X.aux_sym_1545 a).aux_sym_9054 ⊞₂ (aux_sym_5601 X a b).up = X.ζ (aux_sym_251 (aux_sym_253 b)) := by
  rw [X.aux_eq_lem_3632, aux_eq_lem_9713 X h, X.aux_sym_8186.mod _ _ (.inr (aux_lem_33376 1 a)) (.inl (submodule_lem_22 _ _)), eq_of_prime_lem_137, aux_eq_lem_715 h,
    X.aux_sym_8186.top, aux_sym_7494, aux_sym_4274]

theorem aux_sym_6982 (s : OnePoint (aux_sym_7932 p)) : aux_sym_106 X a b s = aux_sym_8 X a b s ⊞₂ (aux_sym_5601 X a b).up := by
  rw [aux_sym_106, ← aux_eq_lem_3917 X h, ← X.aux_eq_lem_13061]
  exact aux_eq_lem_1361 (X.aux_lem_31164 _ _).1 (of_zmod_lem_172 X h 1) (X.aux_lem_31164 _ _).2 s

theorem aux_eq_lem_6398 : aux_sym_106 X a b (1 : aux_sym_7932 p) = AuxNs3026 X a b 1 ⊞₂ (aux_sym_5601 X a b).up := by
  obtain ⟨g, h₀, h₁⟩ := aux_eq_lem_329 (p := p) (m := m) h
  have fib := X.aux_sym_8186.zmod_fld_7 g 1
  rw [eq_of_zmod_lem_34 h₀ h₁, eq_of_zmod_lem_34 h₀ h₁, h₀, h₁, ZMod.val_one, Nat.cast_one, aux_sym_7494, ← aux_eq_lem_9713 X h] at fib
  have one : aux_sym_138 (K := aux_sym_7932 p) p ((1 : ZMod p) : OnePoint (ZMod p)) = (1 : aux_sym_7932 p) :=
    congrArg OnePoint.some (map_one (algebraMap (ZMod p) (aux_sym_7932 p)))
  rwa [one] at fib

theorem aux_eq_lem_11583 : aux_sym_8 X a b (1 : aux_sym_7932 p) = AuxNs3026 X a b 1 :=
  (aux_sym_5601 X a b).aux_sym_2786.aux_lem_114 (aux_lem_31453 X h _) (of_zmod_lem_172 X h 1) ((aux_sym_6982 X h _).symm.trans (aux_eq_lem_6398 X h))

theorem aux_eq_lem_10212 (s : aux_sym_7932 p) : X.a (auxDef_10022 p m a b) • aux_sym_106 X a b s = aux_sym_106 X a b (1 - s : aux_sym_7932 p) := by
  obtain ⟨g, h₀, h₁⟩ := aux_eq_lem_329 (p := p) (m := m) h
  have base := congrArg (aux_sym_10033.AuxNs4528.aux_sym_347 · ((1 - s : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))) (X.aux_sym_8186.base g)
  simp only [aux_eq_lem_14502, eq_of_zmod_lem_34 h₀ h₁, h₀, h₁] at base
  rw [aux_sym_106, aux_eq_lem_2356, X.aux_eq_lem_3935 _ (aux_lem_27813 _), X.aux_eq_lem_3935 _ (aux_lem_27813 _), X.aux_eq_lem_3935 _ (.inl (of_zmod_lem_187 0 1)), aux_eq_lem_11027, aux_eq_lem_11027,
    aux_eq_lem_15477 h, aux_eq_lem_5985 h, aux_eq_lem_1162 h, aux_eq_lem_12224, ← aux_eq_lem_7296]
  exact base.symm

theorem aux_eq_lem_14765 (s : aux_sym_7932 p) : X.a (auxDef_10022 p m a b) • aux_sym_8 X a b s = aux_sym_8 X a b (1 - s : aux_sym_7932 p) := by
  have fix := X.aux_eq_lem_11588 (aux_lem_2344 (p := p) (m := m) h)
  have up : X.a (auxDef_10022 p m a b) • (aux_sym_5601 X a b).up = (aux_sym_5601 X a b).up := congrArg AuxNs5727.up fix
  have aux_sym_9054 : X.a (auxDef_10022 p m a b) • (aux_sym_5601 X a b).aux_sym_9054 = (aux_sym_5601 X a b).aux_sym_9054 := congrArg AuxNs5727.aux_sym_9054 fix
  have aux_sym_10934 := AuxNs723.aux_sym_10934 (X.a (auxDef_10022 p m a b)) (aux_lem_31453 X h s)
  rw [up, aux_sym_9054] at aux_sym_10934
  refine (aux_sym_5601 X a b).aux_sym_2786.aux_lem_114 aux_sym_10934 (aux_lem_31453 X h _) ?_
  rw [← aux_sym_6982 X h, ← aux_eq_lem_10212 X h, aux_sym_6982 X h, AuxNs723.aux_sym_7451, up]

theorem aux_lem_17621 (D : ℕ) (t : (aux_sym_7932 p)ˣ) : X.a (auxDef_10022 p m a b) • auxDef_4375 ((X.aux_sym_1545 a).tor p D t)⁻¹ • AuxNs3026 X a b 1 =
    X.a (aux_sym_6009 a (aux_sym_253 b)) • auxDef_4375 ((X.aux_sym_1545 a).tor p D t)⁻¹ • AuxNs3026 X a b (-1) := by
  have fix : X.auxDef_9838 (aux_sym_7439 b (-1)) (X.aux_sym_1545 a) = X.aux_sym_1545 a := X.aux_eq_lem_11588 (aux_lem_10357 _ b _)
  rw [auxDef_10022, map_mul, mul_smul, ← map_inv, ← mul_smul (X.a (aux_sym_7439 b (-1))), X.aux_eq_lem_7418, fix, mul_smul,
    X.aux_eq_lem_3935 _ (.inl (of_zmod_lem_187 0 1)), eq_of_zmod_lem_318 h, one_mul, Units.val_neg, Units.val_one]

theorem aux_lem_12820 (D : ℕ) {σ τ : (aux_sym_7932 p)ˣ} (e : (σ : aux_sym_7932 p) + τ = 1) :
    aux_sym_7087 (X.a (aux_sym_6009 a (aux_sym_253 b)) • auxDef_4375 ((X.aux_sym_1545 a).tor p D σ)⁻¹ • AuxNs3026 X a b (-1))
      (auxDef_4375 ((X.aux_sym_1545 a).tor p D τ)⁻¹ • AuxNs3026 X a b 1) (6 / (p : ℝ) ^ D) := by
  have pow : 1 - (σ : aux_sym_7932 p) ^ p ^ D = (τ : aux_sym_7932 p) ^ p ^ D := by
    rw [sub_eq_iff_eq_add', ← add_pow_char_pow, e, one_pow]
  have left := (aux_lem_29711 (aux_eq_zero_lem_1810 X a) (aux_eq_lem_11583 X h) D σ).smul (X.a (auxDef_10022 p m a b))
  rw [aux_eq_lem_14765 X h, aux_lem_17621 X h, pow] at left
  have both := left.symm.trans (aux_lem_29711 (aux_eq_zero_lem_1810 X a) (aux_eq_lem_11583 X h) D τ)
  rwa [← add_div, show (3 : ℝ) + 3 = 6 by norm_num] at both

theorem aux_lem_11595 (D : ℕ) : (X.aux_sym_1545 a).aux_sym_122 p D 1 (AuxNs3026 X a b 1) :=
  of_prime_lem_46 p (aux_sym_2126 (aux_eq_zero_lem_1810 X a) (aux_eq_lem_11583 X h)) D

end aux_sym_4249.AuxNs4096.AuxNs6353
