module

public import Proofs.Measure.MeasurePrimeFilter3
public import Proofs.Submodule.SubmoduleLinearMapZmodIff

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
theorem aux_sym_62 : AuxNs5976 N 1 := fun _ _ => rfl
theorem mul (h : AuxNs5976 N e) (h' : AuxNs5976 N e') : AuxNs5976 N (e * e') := fun f S => by
  change e.1 (e'.1 _) = (e.1 (e'.1 S)).linearMapDef_4 _
  rw [h', h]
theorem aux_decl_100 {l : List (AuxNs723 (M.Sub Unit))} (h : ∀ e ∈ l, AuxNs5976 N e) : AuxNs5976 N l.prod :=
  List.prod_induction _ (fun _ _ => mul) aux_sym_62 h
theorem aux_sym_303 {u : (aux_sym_340 M)ˣ} (h : N.AuxNs4985 u.1) : AuxNs5976 N (auxDef_4375 u) := fun f S => by
  change (S.linearMapDef_4 _).linearMapDef_4 u.1 = (S.linearMapDef_4 u.1).linearMapDef_4 _
  rw [← AuxStruct26.Sub.aux_eq_lem_2636, ← AuxStruct26.Sub.aux_eq_lem_2636, (h f).eq]
theorem aux_sym_595 (h : AuxNs5976 N e) {f : ℝ → K} {x y : M.F} {c : ℝ} (s : AuxNs4561 (N.aux_sym_262 f) x y c) :
    AuxNs4561 (N.aux_sym_262 f) (e • x) (e • y) c := fun a => by
  rw [AuxNs723.aux_sym_10291, AuxNs723.aux_sym_10291, ← h]
  exact e.1.monotone (s a)
theorem aux_eq_lem_9241 (h : AuxNs5976 N e) (p D : ℕ) (t : Kˣ) : e * auxDef_4375 (N.tor p D t) = auxDef_4375 (N.tor p D t) * e :=
  Subtype.ext (OrderIso.ext (funext fun S => h _ S))
end AuxNs5976

theorem AuxNs3780.aux_lem_16395 {N : AuxNs5727 M} {p : ℕ} {ι : Type} {y : ℕ → ι → M.F} (h : AuxNs3780 N p y) {e : ℕ → ι → AuxNs723 (M.Sub Unit)}
    (he : ∀ D i, AuxNs5976 N (e D i)) : AuxNs3780 N p fun D i => e D i • y D i := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.mono fun D hD i f hf hp => (he D i).aux_sym_595 (hD i f hf hp)⟩
end AuxNs4985

section AuxNs972
variable {p m : ℕ}
theorem aux_lem_26913 {k : ℕ →₀ ℤ} {a : ℕ} {u : aux_sym_7019 p m} (h : ∀ l, l ≠ a → u l ≠ 0 → k l = k a) :
    AuxNs1569 (aux_sym_6009 a u) k k := aux_lem_25150 (aux_iff_lem_519.2 fun l hl => by
  by_cases hla : l = a
  · rw [hla, Finsupp.erase_same]
  · rw [Finsupp.erase_ne hla]
    exact not_not.1 fun hu => hl (h l hla hu))
theorem aux_eq_lem_4736 {a : ℕ} (ha : a ≠ 0) {w : aux_sym_7019 p m} (hw : w 0 = 0) (u : aux_sym_7019 p m) :
    aux_sym_6009 a w * aux_sym_6009 0 u = aux_sym_6009 0 (u + u a • w.erase a) * aux_sym_6009 a w := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  change (aux_sym_6009 a w).1 ((aux_sym_6009 0 u).1 v) = (aux_sym_6009 0 _).1 ((aux_sym_6009 a w).1 v)
  have h0 : (w.erase a) 0 = 0 := by rw [Finsupp.erase_ne ha.symm, hw]
  have h1 : (u a • w.erase a).erase 0 = u a • w.erase a :=
    Finsupp.erase_of_notMem_support (by simp [h0])
  simp only [aux_eq_lem_14912, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.erase_ne ha, h0, Finsupp.erase_add, h1,
    smul_eq_mul, mul_zero, add_zero, add_smul, smul_add, mul_smul]
  abel
theorem aux_lem_27813 (v : aux_sym_7019 p m) : AuxNs3625 (aux_sym_251 v) := Or.inl (Submodule.fg_span_singleton v)
theorem aux_lem_12418 (k : ℕ →₀ ℤ) (a : ℕ) : AuxNs5223 k (aux_sym_251 (aux_sym_253 a : aux_sym_7019 p m)) :=
  aux_lem_14350 (c := k a) ((Submodule.span_singleton_le_iff_mem _ _).2 (Finsupp.single_mem_supported _ _ rfl))
end AuxNs972

variable {p m : ℕ} [Fact p.Prime] {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} (X : AuxNs2134 m Ω κ) {ι : Type}

namespace AuxNs2134
theorem aux_lem_2434 {g : aux_sym_2902 p m} {N : AuxNs5727 Ω} (h : X.auxDef_9838 g N = N) : AuxNs5976 N (X.a g) := fun f S => by
  change (X.act.hom g).app Unit _ = ((X.act.hom g).app Unit S).linearMapDef_4 _
  rw [aux_eq_lem_2844, N.aux_eq_lem_3593 (X.act.aux_lem_29522 g)]
  exact congrArg (fun N' : AuxNs5727 Ω => AuxStruct26.Sub.linearMapDef_4 (N'.aux_sym_262 f) _) h
theorem aux_lem_15779 {k : ℕ →₀ ℤ} {a : ℕ} {u : aux_sym_7019 p m} (h : ∀ l, l ≠ a → u l ≠ 0 → k l = k a) (D : ℕ) (t : aux_sym_7932 p) :
    AuxNs5976 (X.aux_decl_439 k) (X.aux_sym_9676 a u D t) := by
  unfold aux_sym_9676
  split_ifs with ht
  · exact AuxNs5976.aux_sym_62
  · have hc : (X.aux_decl_439 k).AuxNs4985 ((X.aux_sym_1545 a).tor p D (Units.mk0 t ht)).1 := X.aux_lem_18250 _ _ _
    exact ((AuxNs5976.aux_sym_303 hc.aux_decl_130).mul (X.aux_lem_2434 (X.aux_eq_lem_11588 (aux_lem_26913 h)))).mul (AuxNs5976.aux_sym_303 hc)
theorem aux_lem_11928 {k : ℕ →₀ ℤ} {𝔴 : AuxNs2790 p m ι} (h : ∀ x ∈ 𝔴, ∀ l, l ≠ 0 → x.1 l ≠ 0 → k l = k 0) (D : ℕ) (i : ι) :
    AuxNs5976 (X.aux_decl_439 k) (X.aux_sym_4045 𝔴 D i) := by
  refine AuxNs5976.aux_decl_100 fun e he => ?_
  simp only [AuxNs2790.at, List.map_map, List.mem_map] at he
  obtain ⟨x, hx, rfl⟩ := he
  exact X.aux_lem_15779 (h x hx) D _
theorem aux_eq_lem_14959 (k : ℕ →₀ ℤ) (a D : ℕ) (t : (aux_sym_7932 p)ˣ) :
    auxDef_4375 ((X.aux_decl_439 k).tor p D t) • X.ζ (aux_sym_251 (aux_sym_253 a)) = X.ζ (aux_sym_251 (aux_sym_253 a)) :=
  aux_eq_lem_16080 fun c => AuxNs5727.aux_lem_17870 (X.aux_lem_28082 (aux_lem_27813 _) (aux_lem_12418 k a) c) _

theorem aux_eq_lem_3639 (x : aux_sym_7019 p m × (ι → aux_sym_7932 p)) (𝔴 : AuxNs2790 p m ι) (D : ℕ) (i : ι) :
    X.aux_sym_4045 (x :: 𝔴) D i = X.aux_sym_9676 0 x.1 D (x.2 i) * X.aux_sym_4045 𝔴 D i := by simp [aux_sym_4045, aux_sym_10449, AuxNs2790.at]
theorem aux_eq_lem_5633 (D : ℕ) (i : ι) : X.aux_sym_4045 ([] : AuxNs2790 p m ι) D i = 1 := rfl
theorem aux_eq_lem_12996 (𝔴 : AuxNs2790 p m ι) (D : ℕ) (i : ι) : X.aux_decl_298 𝔴 D i = X.aux_sym_4045 𝔴 D i • X.ζ (aux_sym_251 (aux_sym_253 0)) := rfl
theorem aux_eq_lem_4039 (x : aux_sym_7019 p m × (ι → aux_sym_7932 p)) (𝔴 : AuxNs2790 p m ι) (D : ℕ) (i : ι) :
    X.aux_decl_298 (x :: 𝔴) D i = X.aux_sym_9676 0 x.1 D (x.2 i) • X.aux_decl_298 𝔴 D i := by rw [aux_eq_lem_12996, aux_eq_lem_3639, mul_smul, aux_eq_lem_12996]
theorem aux_lem_2051 (𝔴 : AuxNs2790 p m ι) (r : ι → (aux_sym_7932 p)ˣ) (D : ℕ) (i : ι) :
    auxDef_4375 ((X.aux_sym_1545 0).tor p D (r i))⁻¹ * X.aux_sym_4045 𝔴 D i * auxDef_4375 ((X.aux_sym_1545 0).tor p D (r i)) =
      X.aux_sym_4045 (𝔴.map fun x => (x.1, (fun i => (r i : aux_sym_7932 p)) * x.2)) D i := by
  induction 𝔴 with
  | nil => simp [aux_eq_lem_5633]
  | cons x 𝔴 ih =>
    rw [List.map_cons, aux_eq_lem_3639, aux_eq_lem_3639, ← ih]
    simp only [Pi.mul_apply]
    rw [← aux_lem_9033, map_inv]
    group
theorem aux_eq_lem_5991 {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (u : aux_sym_7019 p m) (D : ℕ) (t : aux_sym_7932 p) :
    X.a (aux_sym_6009 a (aux_sym_253 b)) * X.aux_sym_9676 0 u D t = X.aux_sym_9676 0 (u + u a • aux_sym_253 b) D t * X.a (aux_sym_6009 a (aux_sym_253 b)) := by
  unfold aux_sym_9676
  split_ifs with ht
  · rw [mul_one, one_mul]
  have hc : AuxNs5976 (X.aux_sym_1545 0) (X.a (aux_sym_6009 a (aux_sym_253 b))) := X.aux_lem_2434 (X.aux_eq_lem_11588 (aux_lem_26913 fun l _ hl => by
    obtain rfl : l = b := by
      by_contra h
      exact hl (Finsupp.single_eq_of_ne h)
    rw [Finsupp.single_eq_of_ne ha, Finsupp.single_eq_of_ne hb]))
  have h₁ : Commute (X.a (aux_sym_6009 a (aux_sym_253 b))) (auxDef_4375 ((X.aux_sym_1545 0).tor p D (Units.mk0 t ht))) := hc.aux_eq_lem_9241 p D _
  have h₂ := congrArg X.a (aux_eq_lem_4736 ha (w := aux_sym_253 b) (Finsupp.single_eq_of_ne hb.symm) u)
  rw [map_mul, map_mul, Finsupp.erase_single_ne hab] at h₂
  rw [map_inv, ← mul_assoc, ← mul_assoc, h₁.inv_right.eq, mul_assoc _ (X.a _) (X.a _), h₂, mul_assoc, mul_assoc,
    h₁.eq]
  simp only [mul_assoc]
open Classical in
theorem aux_eq_zero_lem_1493 {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (s : ι → aux_sym_7932 p) (𝔴 : AuxNs2790 p m ι) (D : ℕ) (i : ι) :
    (if s i = 0 then 1 else X.a (aux_sym_6009 a (aux_sym_253 b))) • X.aux_decl_298 𝔴 D i =
      X.aux_decl_298 (𝔴.flatMap fun x => [x, (x.1 a • aux_sym_253 b, (fun i => if s i = 0 then 0 else 1) * x.2)]) D i := by
  induction 𝔴 with
  | nil =>
    rw [List.flatMap_nil, aux_eq_lem_10802]
    split_ifs
    · exact one_smul _ _
    · rw [X.aux_eq_lem_3935 _ (aux_lem_27813 _), aux_eq_lem_11027, aux_eq_lem_14912, Finsupp.single_eq_of_ne ha, zero_smul, add_zero]
  | cons x 𝔴 ih =>
    rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append, aux_eq_lem_4039, aux_eq_lem_4039, aux_eq_lem_4039, ← ih]
    by_cases hs : s i = 0
    · simp [hs, aux_sym_10530]
    · simp only [hs, ite_false, Pi.mul_apply, one_mul, ← mul_smul]
      rw [X.aux_eq_lem_5991 ha hb hab, aux_eq_lem_3737, mul_assoc]
end AuxNs2134

end aux_sym_4249.AuxNs4096
