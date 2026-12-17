module

public import Proofs.Measure.MeasurePrimeFilter18
public import Proofs.Matrix.MatrixPrimeNnrealEq3
public import Proofs.Submodule.SubmoduleZmodPrime9

@[expose] public section

open scoped NNReal OnePoint
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs6353
open aux_sym_10020 aux_sym_4249.aux_sym_1256
variable {p m : ℕ} [Fact p.Prime] {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} (X : AuxNs2134 m Ω κ)
  {a b : ℕ} (h : a ≠ b)

abbrev aux_sym_5601 (a b : ℕ) : AuxNs5727 Ω := X.aux_decl_439 (aux_sym_4640 a b)
abbrev AuxNs3026 (a b : ℕ) (s : ZMod (p ^ (m + 1))) : Ω.F := X.ζ (aux_sym_4184 0 a b s)
abbrev aux_sym_8 (a b : ℕ) (s : OnePoint (aux_sym_7932 p)) : Ω.F := auxDef_13127 (X.aux_sym_1545 a) (AuxNs3026 X a b 1) s
abbrev aux_sym_106 (a b : ℕ) (s : OnePoint (aux_sym_7932 p)) : Ω.F :=
  aux_decl_602 (X.ζ (aux_sym_251 (aux_sym_253 a))) (AuxNs3026 X a b 1) (X.ζ (aux_sym_251 (aux_sym_253 b))) s

omit [Fact p.Prime] in
theorem aux_lem_27813 (v : aux_sym_7019 p m) : AuxNs3625 (aux_sym_251 v) := .inl (Submodule.fg_span_singleton v)
theorem aux_eq_zero_lem_1810 (a : ℕ) (c : ℝ) : (X.aux_sym_1545 a).up.aux_decl_3 {c} = 0 := by
  rw [X.aux_eq_lem_13061, X.aux_eq_lem_16225 (a := a) (by simp), X.aux_sym_6054]
include h
theorem aux_eq_lem_9713 : (aux_sym_5601 X a b).up = X.ζ (.span _ {aux_sym_253 a, aux_sym_253 b}) :=
  (X.eq_of_finset_lem_279 _ (finset_eq_lem_101 h)).1.trans (congrArg X.ζ (aux_eq_lem_7465 h))
theorem of_zmod_lem_172 (s : ZMod (p ^ (m + 1))) : (aux_sym_5601 X a b).AuxNs5301 (AuxNs3026 X a b s) :=
  X.aux_lem_28082 (.inl (of_zmod_lem_187 0 s)) (aux_lem_14350 ((le_of_zmod_lem_59 0 s).trans (aux_eq_lem_7465 h).ge))
theorem aux_lem_31453 (s : OnePoint (aux_sym_7932 p)) : (aux_sym_5601 X a b).AuxNs5301 (aux_sym_8 X a b s) :=
  aux_lem_26530 (X.aux_lem_31164 _ _).1 (of_zmod_lem_172 X h 1) (X.aux_lem_31164 _ _).2 s
theorem aux_eq_lem_3917 : (X.aux_sym_1545 a).aux_sym_9054 ⊞₂ (aux_sym_5601 X a b).up = X.ζ (aux_sym_251 (aux_sym_253 b)) := by
  rw [X.aux_eq_lem_3632, aux_eq_lem_9713 X h, X.aux_sym_8186.mod _ _ (.inr (aux_lem_33376 1 a)) (.inl (submodule_lem_22 _ _)), eq_of_prime_lem_137,
    aux_eq_lem_715 h, X.aux_sym_8186.top, aux_sym_3680]
theorem aux_sym_6982 (s : OnePoint (aux_sym_7932 p)) : aux_sym_106 X a b s = aux_sym_8 X a b s ⊞₂ (aux_sym_5601 X a b).up := by
  rw [aux_sym_106, ← aux_eq_lem_3917 X h, ← X.aux_eq_lem_13061 a]
  exact aux_eq_lem_1361 (X.aux_lem_31164 _ _).1 (of_zmod_lem_172 X h 1) (X.aux_lem_31164 _ _).2 s
theorem aux_eq_lem_6398 : aux_sym_106 X a b (1 : aux_sym_7932 p) = AuxNs3026 X a b 1 ⊞₂ (aux_sym_5601 X a b).up := by
  obtain ⟨g, h₀, h₁⟩ := aux_eq_lem_329 (p := p) (m := m) h
  rw [aux_sym_7494, aux_eq_lem_9713 X h]
  convert X.aux_sym_8186.zmod_fld_7 g 1 using 2 <;> simp [h₀, h₁, eq_of_zmod_lem_34 h₀ h₁, ZMod.val_one, aux_sym_138]
theorem aux_eq_lem_11583 : aux_sym_8 X a b (1 : aux_sym_7932 p) = AuxNs3026 X a b 1 := by
  have e := congrArg (· ⊞₂ (aux_sym_5601 X a b).aux_sym_9054) ((aux_sym_6982 X h _).symm.trans (aux_eq_lem_6398 X h))
  simpa only [(aux_sym_5601 X a b).aux_sym_2786.aux_eq_lem_8972 (aux_lem_31453 X h _),
    (aux_sym_5601 X a b).aux_sym_2786.aux_eq_lem_8972 (of_zmod_lem_172 X h 1)] using e
theorem aux_eq_lem_10212 (s : aux_sym_7932 p) : X.a (auxDef_10022 p m a b) • aux_sym_106 X a b s = aux_sym_106 X a b (1 - s : aux_sym_7932 p) := by
  obtain ⟨g, h₀, h₁⟩ := aux_eq_lem_329 (p := p) (m := m) h
  have e := X.aux_sym_8186.base g
  simp only [h₀, h₁, eq_of_zmod_lem_34 h₀ h₁] at e
  rw [aux_eq_lem_2356, AuxNs3026, X.aux_eq_lem_3935 _ (aux_lem_27813 _), X.aux_eq_lem_3935 _ (.inl (of_zmod_lem_187 0 1)),
    X.aux_eq_lem_3935 _ (aux_lem_27813 _), aux_eq_lem_11027, aux_eq_lem_11027, aux_eq_lem_5985 h, aux_eq_lem_1162 h, aux_eq_lem_12224, aux_eq_lem_15477 h,
    ← aux_eq_lem_7296, aux_decl_602, ← aux_eq_lem_14502, ← e, aux_eq_lem_14502]
theorem aux_eq_lem_14765 (s : aux_sym_7932 p) : X.a (auxDef_10022 p m a b) • aux_sym_8 X a b s = aux_sym_8 X a b (1 - s : aux_sym_7932 p) := by
  set g := X.a (auxDef_10022 p m a b)
  have M := X.aux_eq_lem_11588 (aux_lem_2344 h)
  have up : g • (aux_sym_5601 X a b).up = _ := congrArg AuxNs5727.up M
  have k := AuxNs723.aux_sym_10934 g (aux_lem_31453 X h s)
  rw [up, show g • (aux_sym_5601 X a b).aux_sym_9054 = _ from congrArg AuxNs5727.aux_sym_9054 M] at k
  have e := congrArg (g • ·) (aux_sym_6982 X h s)
  rw [aux_eq_lem_10212 X h, aux_sym_6982 X h, AuxNs723.aux_sym_7451, up] at e
  simpa only [(aux_sym_5601 X a b).aux_sym_2786.aux_eq_lem_8972 k, (aux_sym_5601 X a b).aux_sym_2786.aux_eq_lem_8972 (aux_lem_31453 X h _)] using
    congrArg (· ⊞₂ (aux_sym_5601 X a b).aux_sym_9054) e.symm
theorem aux_lem_17621 (D : ℕ) (t : (aux_sym_7932 p)ˣ) : X.a (auxDef_10022 p m a b) • auxDef_4375 ((X.aux_sym_1545 a).tor p D t)⁻¹ •
    AuxNs3026 X a b 1 =
    X.a (aux_sym_6009 a (aux_sym_253 b)) • auxDef_4375 ((X.aux_sym_1545 a).tor p D t)⁻¹ • AuxNs3026 X a b (-1) := by
  rw [auxDef_10022, map_mul, mul_smul, ← map_inv ((X.aux_sym_1545 a).tor p D), ← mul_smul (X.a (aux_sym_7439 b (-1))),
    X.aux_eq_lem_7418, mul_smul, AuxNs3026, X.aux_eq_lem_3935 _ (.inl (of_zmod_lem_187 0 1)), eq_of_zmod_lem_318 h, AuxNs2134.aux_sym_1545,
    X.aux_eq_lem_11588 (aux_lem_10357 _ b _), one_mul, Units.val_neg, Units.val_one]
theorem aux_lem_12820 (D : ℕ) {σ τ : (aux_sym_7932 p)ˣ} (e : (σ : aux_sym_7932 p) + τ = 1) :
    aux_sym_7087 (X.a (aux_sym_6009 a (aux_sym_253 b)) • auxDef_4375 ((X.aux_sym_1545 a).tor p D σ)⁻¹ • AuxNs3026 X a b (-1))
      (auxDef_4375 ((X.aux_sym_1545 a).tor p D τ)⁻¹ • AuxNs3026 X a b 1) (6 / (p : ℝ) ^ D) := by
  have fr : (1 - (σ : aux_sym_7932 p) ^ p ^ D : aux_sym_7932 p) = (τ : aux_sym_7932 p) ^ p ^ D := by
    rw [sub_eq_iff_eq_add', ← add_pow_char_pow, e, one_pow]
  have n := aux_lem_29711 (aux_eq_zero_lem_1810 X a) (aux_eq_lem_11583 X h) D
  have hs := ((n σ).smul (X.a (auxDef_10022 p m a b))).symm
  rw [aux_lem_17621 X h, aux_eq_lem_14765 X h, fr] at hs
  exact (hs.trans (n τ)).mono (by ring_nf; rfl)
theorem aux_lem_11595 (D : ℕ) : (X.aux_sym_1545 a).aux_sym_122 p D 1 (AuxNs3026 X a b 1) :=
  of_prime_lem_46 p (aux_sym_2126 (aux_eq_zero_lem_1810 X a) (aux_eq_lem_11583 X h)) D
end aux_sym_4249.AuxNs4096.AuxNs6353
