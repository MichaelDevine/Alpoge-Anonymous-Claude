module

public import Proofs.Measure.MeasurePrimeFilter14
public import Proofs.Submodule.SubmoduleLinearMapZmodIff2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_4249.aux_sym_1256

section AuxNs4985
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

def AuxNs5976 (N : AuxNs5727 M) (e : AuxNs723 (M.Sub Unit)) : Prop :=
  ∀ f S, e.1 (S.linearMapDef_4 (N.aux_sym_262 f)) = (e.1 S).linearMapDef_4 (N.aux_sym_262 f)

namespace AuxNs5976
variable {N : AuxNs5727 M} {e e' : AuxNs723 (M.Sub Unit)}
theorem aux_sym_62 : AuxNs5976 N 1 :=
  fun _ _ => rfl
theorem mul (h : AuxNs5976 N e) (h' : AuxNs5976 N e') : AuxNs5976 N (e * e') :=
  fun f S => (congrArg e.1 (h' f S)).trans (h f _)
theorem aux_decl_100 {l : List (AuxNs723 (M.Sub Unit))} (h : ∀ e ∈ l, AuxNs5976 N e) : AuxNs5976 N l.prod :=
  List.prod_induction _ (fun _ _ => mul) aux_sym_62 h
theorem aux_sym_303 {u : (aux_sym_340 M)ˣ} (h : N.AuxNs4985 u.1) : AuxNs5976 N (auxDef_4375 u) :=
  fun f S => by
    change (S.linearMapDef_4 _).linearMapDef_4 u.1 = (S.linearMapDef_4 u.1).linearMapDef_4 _
    rw [← AuxStruct26.Sub.aux_eq_lem_2636, ← AuxStruct26.Sub.aux_eq_lem_2636, (h f).eq]
theorem aux_sym_595 (h : AuxNs5976 N e) {f : ℝ → K} {x y : M.F} {c : ℝ} (s : AuxNs4561 (N.aux_sym_262 f) x y c) :
    AuxNs4561 (N.aux_sym_262 f) (e • x) (e • y) c :=
  fun a => by
    rw [AuxNs723.aux_sym_10291, AuxNs723.aux_sym_10291, ← h]
    exact e.1.monotone (s a)
theorem aux_eq_lem_9241 (h : AuxNs5976 N e) (p D : ℕ) (t : Kˣ) :
    e * auxDef_4375 (N.tor p D t) = auxDef_4375 (N.tor p D t) * e :=
  Subtype.ext (OrderIso.ext (funext fun S => h _ S))
end AuxNs5976

theorem AuxNs3780.aux_lem_16395 {N : AuxNs5727 M} {p : ℕ} {ι : Type} {y : ℕ → ι → M.F} (h : AuxNs3780 N p y)
    {e : ℕ → ι → AuxNs723 (M.Sub Unit)}
    (he : ∀ D i, AuxNs5976 N (e D i)) : AuxNs3780 N p fun D i => e D i • y D i :=
  h.imp fun _ hc => hc.mono fun D hD i f hf hp => (he D i).aux_sym_595 (hD i f hf hp)
end AuxNs4985

section AuxNs972
variable {p m : ℕ}
theorem aux_lem_26913 {k : ℕ →₀ ℤ} {a : ℕ} {u : aux_sym_7019 p m} (h : ∀ l, l ≠ a → u l ≠ 0 → k l = k a) :
    AuxNs1569 (aux_sym_6009 a u) k k :=
  aux_lem_25150 (aux_iff_lem_519.2 fun l hl => by
    by_cases e : l = a
    · rw [e, Finsupp.erase_same]
    · rw [Finsupp.erase_ne e]
      exact not_not.1 fun hu => hl (h l e hu))
theorem aux_eq_lem_4736 {a : ℕ} (ha : a ≠ 0) {w : aux_sym_7019 p m} (hw : w 0 = 0) (u : aux_sym_7019 p m) :
    aux_sym_6009 a w * aux_sym_6009 0 u = aux_sym_6009 0 (u + u a • w.erase a) * aux_sym_6009 a w :=
  Subtype.ext (LinearEquiv.ext fun v => Finsupp.ext fun l => by
    change ((aux_sym_6009 a w).1 ((aux_sym_6009 0 u).1 v)) l = ((aux_sym_6009 0 _).1 ((aux_sym_6009 a w).1 v)) l
    simp only [aux_eq_lem_14912, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.erase_apply, smul_eq_mul]
    split_ifs <;> simp_all <;> ring)
theorem aux_lem_27813 (v : aux_sym_7019 p m) : AuxNs3625 (aux_sym_251 v) :=
  .inl (Submodule.fg_span_singleton _)
theorem aux_lem_12418 (k : ℕ →₀ ℤ) (a : ℕ) : AuxNs5223 k (aux_sym_251 (aux_sym_253 a : aux_sym_7019 p m)) :=
  aux_lem_14350 ((Submodule.span_singleton_le_iff_mem _ _).2
    (aux_iff_lem_519.2 fun l hl => Finsupp.single_eq_of_ne fun e => hl (by rw [e])))
end AuxNs972

variable {p m : ℕ} [Fact p.Prime] {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} (X : AuxNs2134 m Ω κ) {ι : Type}

namespace AuxNs2134
theorem aux_lem_2434 {g : aux_sym_2902 p m} {N : AuxNs5727 Ω} (h : X.auxDef_9838 g N = N) : AuxNs5976 N (X.a g) :=
  fun f S => by
    change (X.act.hom g).app Unit (S.linearMapDef_4 _) = ((X.act.hom g).app Unit S).linearMapDef_4 _
    rw [aux_eq_lem_2844, N.aux_eq_lem_3593 (X.act.aux_lem_29522 g), show N.map (X.act.aux_lem_29522 g) = N from h]
theorem aux_lem_15779 {k : ℕ →₀ ℤ} {a : ℕ} {u : aux_sym_7019 p m} (h : ∀ l, l ≠ a → u l ≠ 0 → k l = k a)
    (D : ℕ) (t : aux_sym_7932 p) :
    AuxNs5976 (X.aux_decl_439 k) (X.aux_sym_9676 a u D t) := by
  unfold aux_sym_9676
  split
  · exact AuxNs5976.aux_sym_62
  · exact ((AuxNs5976.aux_sym_303 (X.aux_lem_18250 k _ _).aux_decl_130).mul (X.aux_lem_2434 (X.aux_eq_lem_11588 (aux_lem_26913 h)))).mul
      (AuxNs5976.aux_sym_303 (X.aux_lem_18250 k _ _))
theorem aux_lem_11928 {k : ℕ →₀ ℤ} {𝔴 : AuxNs2790 p m ι} (h : ∀ x ∈ 𝔴, ∀ l, l ≠ 0 → x.1 l ≠ 0 → k l = k 0)
    (D : ℕ) (i : ι) :
    AuxNs5976 (X.aux_decl_439 k) (X.aux_sym_4045 𝔴 D i) := by
  unfold aux_sym_4045 aux_sym_10449 AuxNs2790.at
  refine AuxNs5976.aux_decl_100 fun e he => ?_
  simp only [List.map_map, List.mem_map, Function.comp_apply] at he
  obtain ⟨x, hx, rfl⟩ := he
  exact X.aux_lem_15779 (h x hx) D _
theorem aux_eq_lem_14959 (k : ℕ →₀ ℤ) (a D : ℕ) (t : (aux_sym_7932 p)ˣ) :
    auxDef_4375 ((X.aux_decl_439 k).tor p D t) • X.ζ (aux_sym_251 (aux_sym_253 a)) = X.ζ (aux_sym_251 (aux_sym_253 a)) :=
  aux_eq_lem_16080 fun c => AuxNs5727.aux_lem_17870 (X.aux_lem_28082 (aux_lem_27813 _) (aux_lem_12418 k a) c) _

theorem aux_eq_lem_3639 (x : aux_sym_7019 p m × (ι → aux_sym_7932 p)) (𝔴 : AuxNs2790 p m ι) (D : ℕ) (i : ι) :
    X.aux_sym_4045 (x :: 𝔴) D i = X.aux_sym_9676 0 x.1 D (x.2 i) * X.aux_sym_4045 𝔴 D i := by simp [aux_sym_4045, aux_sym_10449, AuxNs2790.at]
theorem aux_eq_lem_12996 (𝔴 : AuxNs2790 p m ι) (D : ℕ) (i : ι) : X.aux_decl_298 𝔴 D i = X.aux_sym_4045 𝔴 D i • X.ζ (aux_sym_251 (aux_sym_253 0)) := rfl
theorem aux_eq_lem_4039 (x : aux_sym_7019 p m × (ι → aux_sym_7932 p)) (𝔴 : AuxNs2790 p m ι) (D : ℕ) (i : ι) :
    X.aux_decl_298 (x :: 𝔴) D i = X.aux_sym_9676 0 x.1 D (x.2 i) • X.aux_decl_298 𝔴 D i :=
  (by rw [aux_eq_lem_12996, aux_eq_lem_12996, aux_eq_lem_3639, mul_smul])
theorem aux_lem_2051 (𝔴 : AuxNs2790 p m ι) (r : ι → (aux_sym_7932 p)ˣ) (D : ℕ) (i : ι) :
    auxDef_4375 ((X.aux_sym_1545 0).tor p D (r i))⁻¹ * X.aux_sym_4045 𝔴 D i * auxDef_4375 ((X.aux_sym_1545 0).tor p D (r i)) =
      X.aux_sym_4045 (𝔴.map fun x => (x.1, (fun i => (r i : aux_sym_7932 p)) * x.2)) D i := by
  induction 𝔴 with
  | nil => simp [aux_sym_4045, aux_sym_10449, AuxNs2790.at]
  | cons x 𝔴 ih =>
    simp only [List.map_cons, aux_eq_lem_3639, Pi.mul_apply]
    rw [← ih, ← aux_lem_9033]
    simp only [map_inv, mul_assoc, mul_inv_cancel_left]
theorem aux_eq_lem_5991 {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (u : aux_sym_7019 p m) (D : ℕ) (t : aux_sym_7932 p) :
    X.a (aux_sym_6009 a (aux_sym_253 b)) * X.aux_sym_9676 0 u D t = X.aux_sym_9676 0 (u + u a • aux_sym_253 b) D t * X.a (aux_sym_6009 a (aux_sym_253 b)) := by
  have hS : AuxNs5976 (X.aux_sym_1545 0) (X.a (aux_sym_6009 a (aux_sym_253 b))) := X.aux_lem_2434 (X.aux_eq_lem_11588 (aux_lem_26913 fun l _ hl => by
    have hlb : l = b := not_not.1 fun e => hl (Finsupp.single_eq_of_ne e)
    rw [hlb, Finsupp.single_eq_of_ne hb, Finsupp.single_eq_of_ne ha]))
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · rw [aux_sym_10530, aux_sym_10530, mul_one, one_mul]
  have h1 := hS.aux_eq_lem_9241 p D t⁻¹
  rw [map_inv] at h1
  have h_step_45126 : X.a (aux_sym_6009 a (aux_sym_253 b)) * X.a (aux_sym_6009 0 u) =
      X.a (aux_sym_6009 0 (u + u a • aux_sym_253 b)) * X.a (aux_sym_6009 a (aux_sym_253 b)) := by
    rw [← map_mul, ← map_mul, aux_eq_lem_4736 ha (Finsupp.single_eq_of_ne hb.symm) u,
      Finsupp.erase_single_ne hab]
  rw [aux_sym_9676, aux_sym_9676, dite_eq_right t.ne_zero, dite_eq_right t.ne_zero, Units.mk0_val,
    ← mul_assoc, ← mul_assoc, h1]
  simp only [mul_assoc]
  rw [← mul_assoc (X.a (aux_sym_6009 a (aux_sym_253 b))) (X.a (aux_sym_6009 0 u)), h_step_45126]
  simp only [mul_assoc, hS.aux_eq_lem_9241 p D t]
open Classical in
theorem aux_eq_zero_lem_1493 {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (s : ι → aux_sym_7932 p) (𝔴 : AuxNs2790 p m ι)
    (D : ℕ) (i : ι) :
    (if s i = 0 then 1 else X.a (aux_sym_6009 a (aux_sym_253 b))) • X.aux_decl_298 𝔴 D i =
      X.aux_decl_298 (𝔴.flatMap fun x => [x, (x.1 a • aux_sym_253 b,
        (fun i => if s i = 0 then 0 else 1) * x.2)]) D i := by
  induction 𝔴 with
  | nil =>
    rw [List.flatMap_nil, aux_eq_lem_10802]
    split_ifs
    · exact one_smul _ _
    · rw [X.aux_eq_lem_3935 _ (aux_lem_27813 _), aux_eq_lem_11027, aux_eq_lem_6405 _ ha.symm]
  | cons x 𝔴 ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, aux_eq_lem_4039, ← ih, Pi.mul_apply]
    by_cases hs : s i = 0
    · simp only [hs, if_true, zero_mul, aux_sym_10530, one_smul]
    · simp only [hs, if_false, one_mul]
      conv_lhs => rw [smul_smul, X.aux_eq_lem_5991 ha hb hab, X.aux_eq_lem_3737, mul_smul, mul_smul]
end AuxNs2134

end aux_sym_4249.AuxNs4096
