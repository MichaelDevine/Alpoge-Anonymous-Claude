module

public import Proofs.Measure.MeasureZmodPrime134
public import Proofs.Submodule.SubmoduleLinearMapZmodEq4
import Proofs.Submodule.SubmoduleZmodPrime7

@[expose] public section

open Filter
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs2871
open aux_sym_10020 aux_sym_4249.aux_sym_1256
variable {p m : ℕ} [Fact p.Prime] {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} (X : AuxNs2134 m Ω κ) {ι : Type}
  {a b c d i D : ℕ} {k : ℕ →₀ ℤ} {N : aux_sym_10453 p m} {s q : ZMod (p ^ (m + 1))}

theorem aux_eq_lem_352 {n : AuxNs5727 Ω} {y : Ω.F} (h : n.AuxNs5301 y) (D : ℕ) (t : (aux_sym_7932 p)ˣ) :
    auxDef_4375 (n.tor p D t) • y = y :=
  aux_eq_lem_16080 fun a => AuxNs5727.aux_lem_17870 (h a) _
theorem aux_eq_lem_3495 {n : AuxNs5727 Ω} {y : Ω.F} (h : n.AuxNs5301 y) (D : ℕ) (t : (aux_sym_7932 p)ˣ) :
    auxDef_4375 (n.tor p D t)⁻¹ • y = y := by
  rw [← map_inv]
  exact aux_eq_lem_352 h D t⁻¹
theorem aux_eq_lem_6103 (g : aux_sym_2902 p m) (n : AuxNs5727 Ω) (D : ℕ) (t : (aux_sym_7932 p)ˣ) (y : Ω.F) :
    X.a g • auxDef_4375 (n.tor p D t)⁻¹ • y = auxDef_4375 ((X.auxDef_9838 g n).tor p D t)⁻¹ • X.a g • y := by
  simp only [← map_inv, ← mul_smul, X.aux_eq_lem_7418]
theorem aux_eq_lem_10466 {g : aux_sym_2902 p m} (h : AuxNs1569 g k k) (D : ℕ) (t : (aux_sym_7932 p)ˣ) (y : Ω.F) :
    X.a g • auxDef_4375 ((X.aux_decl_439 k).tor p D t)⁻¹ • y = auxDef_4375 ((X.aux_decl_439 k).tor p D t)⁻¹ • X.a g • y := by
  rw [aux_eq_lem_6103, X.aux_eq_lem_11588 h]
theorem aux_lem_32271 {g g' : aux_sym_2902 p m} (h : AuxNs1569 g k k) (h' : AuxNs1569 g' k k) : AuxNs1569 (g * g') k k :=
  fun w => by rw [aux_lem_29333, h' w, h w]
abbrev aux_sym_105 (a c : ℕ) : ℕ →₀ ℤ := Finsupp.single a 1 + Finsupp.single c 1

theorem aux_lem_28271 (h : AuxNs391 a b c d) : AuxNs1569 (aux_sym_3702 q a b c d) (aux_sym_105 a c) (aux_sym_105 a c) :=
  aux_lem_32271 (aux_lem_25150 (by simp [Finsupp.single_apply, h.ac, h.ac.symm]) q)
    (aux_lem_25150 (by simp [Finsupp.single_apply, h.aux_sym_1303, h.aux_sym_10091.symm, h.ad, h.cd]) q)
private theorem aux_eq_lem_15370 (h : AuxNs391 a b c d) :
    (aux_sym_6009 a (aux_sym_253 b) * aux_sym_6009 c (aux_sym_253 d) : aux_sym_2902 p m) = aux_sym_6009 c (aux_sym_253 d) * aux_sym_6009 a (aux_sym_253 b) := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  simp only [aux_eq_lem_179, aux_eq_lem_14912, Finsupp.erase_single_ne h.aux_sym_1303, Finsupp.erase_single_ne h.cd,
    Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.single_apply, h.ad.symm, h.aux_sym_10091, if_false, smul_eq_mul, mul_zero,
    add_zero]
  abel

theorem finsupp_lem_37 (h : a ≠ b) (hs : IsUnit s) : X.AuxNs4544 (Finsupp.single a 1) (aux_sym_4184 i a b s) := by
  obtain ⟨c, d, f⟩ := aux_exists_lem_25 h
  have fg := of_zmod_lem_187 0 c d s
  have h1 := ((((AuxNs2134.AuxNs4544.aux_lem_2017 (X := X) (.inl fg) (finsupp_lem_43 (aux_le_lem_3628 f.ac f.ad))).add
    (X.finsupp_of_zmod_lem f.cd hs)).map (aux_lem_28271 (q := p ^ i) f) (.inl fg)).proj (fg.map _) c).proj
      ((fg.map _).map _) d
  erw [zmod_lem_130 f] at h1
  rwa [aux_sym_105, Finsupp.erase_add, Finsupp.erase_add, Finsupp.erase_single_ne f.ac.symm,
    Finsupp.erase_single, Finsupp.erase_zero, add_zero, Finsupp.erase_single_ne f.ad.symm] at h1
def aux_sym_6521 (a c : ℕ) (N : aux_sym_10453 p m) (D : ℕ) (t : (aux_sym_7932 p)ˣ) : Ω.F :=
  auxDef_4375 ((X.aux_decl_439 (aux_sym_105 a c)).tor p D t)⁻¹ • X.ζ N

theorem aux_lem_12235 (h : AuxNs391 a b c d) (hs : IsUnit s) (t : ι → (aux_sym_7932 p)ˣ) :
    AuxNs2139 p (fun D x => aux_sym_6521 X a c (aux_sym_4184 i a b s) D (t x)) fun D x => X.auxDef_12523 i a b s D (t x) := by
  have e := finsupp_lem_43 (aux_le_lem_3628 (i := i) (s := s) h.ac.symm h.aux_sym_10091.symm)
  refine (AuxNs2139.aux_lem_439 fun D x => ?_).trans ((AuxNs2134.aux_lem_31312 ((finsupp_lem_37 X h.aux_sym_1303 hs).aux_sym_425 ι)
    ((AuxNs2134.AuxNs4544.aux_lem_2017 (.inl (of_zmod_lem_187 i a b s)) e).aux_sym_425 ι) fun x => (t x)⁻¹).trans
      (AuxNs2139.aux_lem_439 fun D x => ?_))
  · simp only [aux_sym_6521, map_inv]
  · rw [map_mul, mul_smul, aux_eq_lem_352 (X.aux_lem_28082 (.inl (of_zmod_lem_187 i a b s)) e)]
    simp only [AuxNs2134.auxDef_12523, AuxNs2134.aux_sym_1545, map_inv]
theorem aux_lem_24365 (h : AuxNs391 a b c d) (t : (aux_sym_7932 p)ˣ) :
    X.a (aux_sym_6009 a (aux_sym_253 b) * aux_sym_6009 c (aux_sym_253 d)) • X.auxDef_12523 i a b s D t =
      X.a (aux_sym_6009 a (aux_sym_253 b)) • X.auxDef_12523 i a b s D t := by
  have g := aux_lem_25150 (a := c) (b := d) (k := Finsupp.single a 1)
    (by simp [Finsupp.single_apply, h.ac, h.ad]) (1 : ZMod (p ^ (m + 1)))
  rw [one_smul] at g
  rw [map_mul, mul_smul, AuxNs2134.auxDef_12523, AuxNs2134.aux_sym_1545, aux_eq_lem_10466 X g, X.aux_eq_lem_3935 _ (.inl (of_zmod_lem_187 _ _ _ _)),
    aux_eq_lem_9323 _ (aux_le_lem_3628 h.ac.symm h.aux_sym_10091.symm)]
abbrev AuxNs1888 (p : ℕ) [Fact p.Prime] : Type := {q : (aux_sym_7932 p)ˣ × (aux_sym_7932 p)ˣ // (q.1 : aux_sym_7932 p) + q.2 = 1}

theorem aux_lem_22242 (h : AuxNs391 a b c d) : AuxNs2139 p (ι := AuxNs1888 p)
    (fun D x => X.a (aux_sym_6009 a (aux_sym_253 b) * aux_sym_6009 c (aux_sym_253 d)) •
      aux_sym_6521 X a c (aux_sym_192 (aux_sym_3702 q a b c d) (aux_sym_4184 0 c d (-1))) D x.1.1)
    fun D x => aux_sym_6521 X a c (aux_sym_192 (aux_sym_3702 q a b c d) (aux_sym_4184 0 c d 1)) D x.1.2 := by
  have aux_sym_6077 : ∀ N D t, aux_sym_6521 X c a N D t = aux_sym_6521 X a c N D t := fun _ _ _ => by
    simp only [aux_sym_6521, aux_sym_105, add_comm]
  have e := fun (s : ZMod (p ^ (m + 1))) (hs : IsUnit s) (t : AuxNs1888 p → (aux_sym_7932 p)ˣ) =>
    (AuxNs2139.aux_lem_439 fun D x => aux_sym_6077 _ _ _).symm.trans (aux_lem_12235 X (i := 0) h.symm hs t)
  have r := ((e _ isUnit_one.neg fun x => x.1.1).smul fun _ _ =>
      X.a (aux_sym_6009 a (aux_sym_253 b) * aux_sym_6009 c (aux_sym_253 d))).trans ((AuxNs2139.aux_lem_439 fun D x => by
        rw [aux_eq_lem_15370 h]; exact aux_lem_24365 X h.symm _).trans
          ((X.aux_lem_6295 h.cd).trans (e _ isUnit_one fun x => x.1.2).symm))
  refine (AuxNs2139.aux_lem_439 fun D x => ?_).trans ((r.smul fun _ _ => X.a (aux_sym_3702 q a b c d)).trans
    (AuxNs2139.aux_lem_439 fun D x => ?_))
  rw [← mul_smul, ← map_mul, ← aux_lem_7562 h, map_mul _ _ (aux_sym_3702 q a b c d), mul_smul]
  all_goals simp only [aux_sym_6521, aux_eq_lem_10466 X (aux_lem_28271 h), X.aux_eq_lem_3935 _ (.inl (of_zmod_lem_187 _ _ _ _))]
theorem zmod_lem_2 (h : AuxNs391 a b c d) (hi : i ≤ m) (t : (aux_sym_7932 p)ˣ) :
    aux_sym_6521 X a c (aux_sym_192 (aux_sym_3702 ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (aux_sym_4184 0 c d s)) D t ⊞₂
        X.ζ (aux_sym_68 1 c d) =
      aux_sym_6521 X a c (aux_sym_4184 i a b s) D t ⊞₂ X.ζ (aux_sym_68 (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (aux_sym_68 1 c d) := by
  have fg := of_zmod_lem_187 i a b s
  have e := X.aux_sym_8186.mod (aux_sym_4184 i a b s ⊔ aux_sym_68 (p ^ (m + 1 - i)) c d) (aux_sym_68 1 c d) (.inl (fg.sup aux_lem_30267))
    (.inl aux_lem_30267)
  rw [sup_assoc, sup_eq_right.2 aux_le_lem_10159, aux_eq_lem_11253 h, X.aux_eq_lem_8038 (.inl fg) (.inl aux_lem_30267)
    ((aux_lem_8484 h.cd).disjoint.symm.mono (le_inf (aux_le_lem_3628 h.ac.symm h.aux_sym_10091.symm)
      (aux_le_lem_3628 h.ad.symm h.aux_sym_2926.symm)) (aux_le_lem_10159 (q := p ^ (m + 1 - i))))] at e
  have e' := X.aux_sym_8186.mod (aux_sym_192 (aux_sym_3702 (p ^ i) a b c d) (aux_sym_4184 0 c d s)) (aux_sym_68 1 c d)
    (.inl ((of_zmod_lem_187 0 c d s).map _)) (.inl aux_lem_30267)
  rw [zmod_lem_159 h, zmod_lem_82 h hi] at e'
  have := congrArg (auxDef_4375 ((X.aux_decl_439 (aux_sym_105 a c)).tor p D t)⁻¹ • ·) (e'.trans e.symm)
  simpa only [aux_sym_6521, AuxNs723.aux_sym_7451, aux_eq_lem_3495 (X.aux_lem_28082 (.inl aux_lem_30267) (aux_lem_5637 _))] using this
theorem aux_eq_lem_2229 (h : AuxNs391 a b c d) :
    X.a (aux_sym_6009 a (aux_sym_253 b) * aux_sym_6009 c (aux_sym_253 d)) • X.ζ (aux_sym_68 q c d) = X.ζ (aux_sym_68 q c d) := by
  rw [X.aux_eq_lem_3935 _ (.inl aux_lem_30267), aux_lem_29333, aux_eq_lem_3832 h.cd, aux_eq_lem_9323 _ (aux_le_lem_3367 h.ac h.ad)]
theorem aux_lem_19276 (h : AuxNs391 a b c d) (hi : i ≤ m) : AuxNs2139 p (ι := AuxNs1888 p)
    (fun D x => X.a (aux_sym_6009 a (aux_sym_253 b)) • X.auxDef_12523 i a b (-1) D x.1.1 ⊞₂
      X.ζ (aux_sym_68 (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (aux_sym_68 1 c d))
    fun D x => X.auxDef_12523 i a b 1 D x.1.2 ⊞₂ X.ζ (aux_sym_68 (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (aux_sym_68 1 c d) := by
  have z := fun q => AuxNs2139.aux_sym_169 (p := p) fun _ (_ : AuxNs1888 p) => X.ζ (aux_sym_68 q c d)
  have s₁ := ((aux_lem_12235 X (i := i) h isUnit_one.neg fun x : AuxNs1888 p => x.1.1).smul fun _ _ =>
    X.a (aux_sym_6009 a (aux_sym_253 b) * aux_sym_6009 c (aux_sym_253 d))).symm.box (z (p ^ (m + 1 - i))) |>.box (z 1)
  have s₂ := (aux_lem_12235 X (i := i) h isUnit_one fun x : AuxNs1888 p => x.1.2).box (z (p ^ (m + 1 - i)))
    |>.box (z 1)
  refine (AuxNs2139.aux_lem_439 fun D x => ?_).trans (s₁.trans ((AuxNs2139.aux_lem_439 fun D x => ?_).trans
    (((aux_lem_22242 X (q := p ^ i) h).box (z 1)).trans
      ((AuxNs2139.aux_lem_439 fun D x => zmod_lem_2 X h hi _).trans s₂))))
  · rw [aux_lem_24365 X h]
  · have e := congrArg (X.a (aux_sym_6009 a (aux_sym_253 b) * aux_sym_6009 c (aux_sym_253 d)) • ·)
      (zmod_lem_2 X h hi (s := -1) (D := D) x.1.1)
    simp only [AuxNs723.aux_sym_7451, aux_eq_lem_2229 X h] at e
    exact e.symm
def AuxNs3102 (a c d : ℕ) (x : Ω.F) : Prop := ∃ (A B : aux_sym_10453 p m) (n : AuxNs5727 Ω) (D : ℕ) (t : (aux_sym_7932 p)ˣ),
  (A.FG ∧ A ≤ hyp 1 c ⊓ hyp 1 d) ∧ (B.FG ∧ B ≤ hyp 1 c ⊓ hyp 1 d) ∧ n.up = X.ζ A ∧
    n.aux_sym_9054 = X.ζ (hyp 1 a) ∧
    x = auxDef_4375 (n.tor p D t)⁻¹ • X.ζ B

theorem aux_lem_16763 (h : AuxNs391 a b c d) (t : (aux_sym_7932 p)ˣ) : AuxNs3102 X a c d (X.auxDef_12523 i a b s D t) :=
  ⟨_, _, X.aux_sym_1545 a, D, t, ⟨aux_lem_24599 _, le_inf (aux_le_lem_1322 (by simp [h.ac])) (aux_le_lem_1322 (by simp [h.ad]))⟩,
    ⟨of_zmod_lem_187 i a b s, le_inf (aux_le_lem_3628 h.ac.symm h.aux_sym_10091.symm) (aux_le_lem_3628 h.ad.symm h.aux_sym_2926.symm)⟩,
    X.aux_eq_lem_13061 a, X.aux_eq_lem_3632 a, rfl⟩
theorem aux_lem_13817 (h : AuxNs391 a b c d) (t : (aux_sym_7932 p)ˣ) :
    AuxNs3102 X a c d (X.a (aux_sym_6009 a (aux_sym_253 b)) • X.auxDef_12523 i a b s D t) := by
  have hm : aux_sym_192 (aux_sym_6009 a (aux_sym_253 b)) (aux_sym_4184 i a b s) = aux_sym_4184 i a b (s + 1) := by
    simpa using eq_of_zmod_lem_122 (i := i) h.aux_sym_1303 s 1
  refine ⟨aux_sym_192 (aux_sym_6009 a (aux_sym_253 b)) (aux_sym_251 (aux_sym_253 a)), aux_sym_4184 i a b (s + 1), X.auxDef_9838 (aux_sym_6009 a (aux_sym_253 b)) (X.aux_sym_1545 a), D, t,
    ⟨(aux_lem_24599 _).map _, ?_⟩, ⟨of_zmod_lem_187 _ _ _ _, le_inf (aux_le_lem_3628 h.ac.symm h.aux_sym_10091.symm)
      (aux_le_lem_3628 h.ad.symm h.aux_sym_2926.symm)⟩, ?_, ?_, ?_⟩
  · rw [aux_eq_lem_11027]
    exact le_inf (aux_le_lem_1322 (by simp [aux_eq_lem_14912, Finsupp.erase_apply, h.ac, h.ac.symm, h.aux_sym_10091]))
      (aux_le_lem_1322 (by simp [aux_eq_lem_14912, Finsupp.erase_apply, h.ad, h.ad.symm, h.aux_sym_2926]))
  · change X.act.aux_sym_4638 _ (X.aux_sym_1545 a).up = _
    rw [X.aux_eq_lem_13061, X.aux_sym_2144 _ _ (.inl (aux_lem_24599 _))]
  · change X.act.aux_sym_4638 _ (X.aux_sym_1545 a).aux_sym_9054 = _
    rw [X.aux_eq_lem_3632, X.aux_sym_2144 _ _ (.inr (aux_lem_33376 1 a)), aux_eq_lem_9323 _ le_rfl]
  · rw [AuxNs2134.auxDef_12523, aux_eq_lem_6103, X.aux_eq_lem_3935 _ (.inl (of_zmod_lem_187 _ _ _ _)), hm]
variable {X} {x : Ω.F}

theorem aux_lem_13942 : AuxNs3202 (hyp 1 c ⊓ hyp 1 d : aux_sym_10453 p m) :=
  (aux_lem_33376 1 c).and (aux_lem_33376 1 d)
theorem AuxNs3102.aux_sym_10934 (h : AuxNs391 a b c d) (hx : AuxNs3102 X a c d x) :
    (X.aux_sym_9828 aux_lem_30267 aux_lem_13942 (aux_lem_8484 h.cd)).AuxNs5301 x := by
  obtain ⟨A, B, n, D, t, ⟨hA, hA'⟩, ⟨hB, hB'⟩, up, aux_sym_9054, rfl⟩ := hx
  have k := fun N hN e =>
    X.aux_sym_8186.toAuxStruct90.aux_lem_31647 (aux_lem_30267 (q := 1)) aux_lem_13942 (aux_lem_8484 h.cd) (N := N) hN (.inr e)
  refine AuxNs5727.AuxNs4985.aux_sym_10934 (AuxNs5727.AuxNs4985.aux_decl_130 (AuxNs5727.aux_lem_32259 (m := n) ?_ ?_ _)) (k _ (.inl hB) hB')
  · rw [up]
    exact k _ (.inl hA) hA'
  · rw [aux_sym_9054]
    exact X.aux_sym_8186.toAuxStruct90.aux_lem_2964 aux_lem_30267 aux_lem_13942 (aux_lem_8484 h.cd) (.inr (aux_lem_33376 1 a))
      (.inl (aux_le_lem_3367 h.ac h.ad))
theorem AuxNs3102.over (h : AuxNs391 a b c d) (hx : AuxNs3102 X a c d x) :
    ∀ l ∈ ({c, d} : Finset ℕ), X.Over {N | AuxNs6004 1 l N} x := by
  obtain ⟨A, B, n, D, t, ⟨hA, hA'⟩, ⟨hB, hB'⟩, up, aux_sym_9054, rfl⟩ := hx
  intro l hl
  have hl' : hyp 1 c ⊓ hyp 1 d ≤ (hyp 1 l : aux_sym_10453 p m) ∧ l ≠ a := by
    simp at hl
    rcases hl with rfl | rfl <;> simp [h.ac.symm, h.ad.symm]
  refine AuxNs2134.Over.aux_sym_303 (AuxNs2134.AuxNs5588.aux_decl_130 (AuxNs2134.AuxNs5588.aux_sym_262 (N := n) ?_ ?_ _))
    (AuxNs2134.Over.zeta (.inl ⟨hB, hB'.trans hl'.1⟩))
  · rw [up]
    exact AuxNs2134.Over.zeta (.inl ⟨hA, hA'.trans hl'.1⟩)
  · rw [aux_sym_9054]
    exact AuxNs2134.Over.zeta (.inr ⟨aux_lem_33376 1 a, (aux_iff_lem_1533 (v := aux_sym_253 l)).2 (by simp [hl'.2])⟩)
theorem aux_lem_32846 (h : AuxNs391 a b c d) (hi : i ≤ m) {x y : ℕ → ι → Ω.F}
    (hx : ∀ D l, AuxNs3102 X a c d (x D l))
    (hy : ∀ D l, AuxNs3102 X a c d (y D l))
    (r : AuxNs2139 p (fun D l => x D l ⊞₂ X.ζ (aux_sym_68 (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (aux_sym_68 1 c d))
      fun D l => y D l ⊞₂ X.ζ (aux_sym_68 (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (aux_sym_68 1 c d)) : AuxNs2139 p x y := by
  have o := X.aux_lem_17618 aux_lem_30267 aux_lem_13942 (aux_lem_8484 h.cd)
  have k := X.aux_sym_8186.toAuxStruct90.aux_lem_31647 aux_lem_30267 aux_lem_13942 (aux_lem_8484 h.cd)
    (N := aux_sym_68 (p ^ (m + 1 - i)) c d) (.inl aux_lem_30267) (.inl aux_le_lem_10159)
  obtain ⟨e, he⟩ := AuxNs2139.aux_lem_114 o (fun D l => o.aux_lem_29127 ((hx D l).aux_sym_10934 h) k)
    (fun D l => o.aux_lem_29127 ((hy D l).aux_sym_10934 h) k) r
  refine ⟨e, he.mono fun D hD l => AuxNs2134.of_finset_i_sup_lem 1 {c, d} (j := fun _ => i)
    (fun _ _ => hi.trans m.le_succ)
    ((hx D l).over h) ((hy D l).over h) ?_⟩
  rw [← zmod_finset_mem_lem_3]
  exact hD l
variable (X) in
theorem aux_lem_17295 (hi : i ≤ m) (h : a ≠ b) : X.auxDef_1318 i a b := by
  obtain ⟨c, d, f⟩ := aux_exists_lem_25 h
  exact aux_lem_32846 f hi (fun D l => aux_lem_13817 X f _) (fun D l => aux_lem_16763 X f _) (aux_lem_19276 X f hi)
end aux_sym_4249.AuxNs4096.AuxNs2871
