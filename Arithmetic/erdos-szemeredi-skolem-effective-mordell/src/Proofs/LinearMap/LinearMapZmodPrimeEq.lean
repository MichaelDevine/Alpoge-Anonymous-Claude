module

public import Proofs.Measure.MeasureZmodPrime46
public import Proofs.Submodule.SubmoduleLinearMapZmodEq2
import Proofs.Submodule.SubmodulePrimeFilter

@[expose] public section

open Filter
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs2871
open aux_sym_10020 aux_sym_4249.aux_sym_1256
variable {p m : ℕ} [Fact p.Prime] {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} (X : AuxNs2134 m Ω κ) {ι : Type}
  {a b c d i D : ℕ} {k : ℕ →₀ ℤ} {N : aux_sym_10453 p m} {s q : ZMod (p ^ (m + 1))}

theorem aux_eq_lem_352 {n : AuxNs5727 Ω} {y : Ω.F} (h : n.AuxNs5301 y) (D : ℕ) (t : (aux_sym_7932 p)ˣ) : auxDef_4375 (n.tor p D t) • y = y :=
  aux_eq_lem_16080 fun a => AuxNs5727.aux_lem_17870 (h a) _

theorem aux_eq_lem_3495 {n : AuxNs5727 Ω} {y : Ω.F} (h : n.AuxNs5301 y) (D : ℕ) (t : (aux_sym_7932 p)ˣ) : auxDef_4375 (n.tor p D t)⁻¹ • y = y := by
  rw [← map_inv, aux_eq_lem_352 h]

theorem aux_eq_lem_6103 (g : aux_sym_2902 p m) (n : AuxNs5727 Ω) (D : ℕ) (t : (aux_sym_7932 p)ˣ) (y : Ω.F) :
    X.a g • auxDef_4375 (n.tor p D t)⁻¹ • y = auxDef_4375 ((X.auxDef_9838 g n).tor p D t)⁻¹ • X.a g • y := by
  rw [← map_inv, ← map_inv, smul_smul, X.aux_eq_lem_7418, mul_smul]

theorem aux_eq_lem_10466 {g : aux_sym_2902 p m} (h : AuxNs1569 g k k) (D : ℕ) (t : (aux_sym_7932 p)ˣ) (y : Ω.F) :
    X.a g • auxDef_4375 ((X.aux_decl_439 k).tor p D t)⁻¹ • y = auxDef_4375 ((X.aux_decl_439 k).tor p D t)⁻¹ • X.a g • y := by
  rw [aux_eq_lem_6103, X.aux_eq_lem_11588 h]

theorem aux_lem_32271 {g g' : aux_sym_2902 p m} (h : AuxNs1569 g k k) (h' : AuxNs1569 g' k k) : AuxNs1569 (g * g') k k := fun w => by
  rw [aux_lem_29333, h' w, h w]

abbrev aux_sym_105 (a c : ℕ) : ℕ →₀ ℤ := Finsupp.single a 1 + Finsupp.single c 1

theorem aux_lem_28271 (h : AuxNs391 a b c d) : AuxNs1569 (aux_sym_3702 q a b c d) (aux_sym_105 a c) (aux_sym_105 a c) :=
  aux_lem_32271 (aux_lem_25150 (by simp [h.ac, h.ac.symm]) q)
    (aux_lem_25150 (by simp [h.aux_sym_1303.symm, h.aux_sym_10091, h.ad.symm, h.cd.symm]) q)

theorem finsupp_lem_37 (h : a ≠ b) (hs : IsUnit s) : X.AuxNs4544 (Finsupp.single a 1) (aux_sym_4184 i a b s) := by
  obtain ⟨c, d, h⟩ := aux_exists_lem_25 h
  have f₀ : X.AuxNs4544 (aux_sym_105 a c) (aux_sym_4184 0 c d s) := .add
    (.aux_lem_2017 (.inl (of_zmod_lem_187 _ _ _ _)) (finsupp_lem_43 (aux_le_lem_3628 h.ac h.ad))) (X.finsupp_of_zmod_lem h.cd hs)
  have f₁ := f₀.map (aux_lem_28271 (q := (p : ZMod (p ^ (m + 1))) ^ i) h) (.inl (of_zmod_lem_187 _ _ _ _))
  have fg := (aux_iff_lem_1092 (g := aux_sym_3702 ((p : ZMod (p ^ (m + 1))) ^ i) a b c d)).2 (of_zmod_lem_187 0 c d s)
  have f₂ := (f₁.proj fg c).proj (fg.map _) d
  have e : ((aux_sym_105 a c).erase c).erase d = Finsupp.single a 1 := by simp [h.ac.symm, h.ad.symm]
  rwa [zmod_lem_130 h, e] at f₂

def aux_sym_6521 (a c : ℕ) (N : aux_sym_10453 p m) (D : ℕ) (t : (aux_sym_7932 p)ˣ) : Ω.F := auxDef_4375 ((X.aux_decl_439 (aux_sym_105 a c)).tor p D t)⁻¹ • X.ζ N

theorem aux_lem_12235 (h : AuxNs391 a b c d) (hs : IsUnit s) (t : ι → (aux_sym_7932 p)ˣ) :
    AuxNs2139 p (fun D x => aux_sym_6521 X a c (aux_sym_4184 i a b s) D (t x)) fun D x => X.auxDef_12523 i a b s D (t x) := by
  have k : (X.aux_decl_439 (Finsupp.single c 1)).AuxNs5301 (X.ζ (aux_sym_4184 i a b s)) :=
    X.aux_lem_28082 (.inl (of_zmod_lem_187 _ _ _ _)) (finsupp_lem_43 (aux_le_lem_3628 h.ac.symm h.aux_sym_10091.symm))
  have := AuxNs2134.aux_lem_31312 ((finsupp_lem_37 X (i := i) h.aux_sym_1303 hs).aux_sym_425 ι) (AuxNs3780.aux_lem_19617 fun _ _ => k) fun x => (t x)⁻¹
  simp only [map_mul, mul_smul, aux_eq_lem_352 k] at this
  simp only [map_inv (AuxNs5727.tor _ _ _)] at this
  exact this

theorem aux_lem_24365 (h : AuxNs391 a b c d) (t : (aux_sym_7932 p)ˣ) :
    X.a (aux_sym_6009 a (aux_sym_253 b) * aux_sym_6009 c (aux_sym_253 d)) • X.auxDef_12523 i a b s D t = X.a (aux_sym_6009 a (aux_sym_253 b)) • X.auxDef_12523 i a b s D t := by
  have g : AuxNs1569 (aux_sym_6009 c (aux_sym_253 d : aux_sym_7019 p m)) (Finsupp.single a 1) (Finsupp.single a 1) := by
    simpa using aux_lem_25150 (k := Finsupp.single a 1) (a := c) (b := d) (by simp [h.ac.symm, h.ad.symm])
      (1 : ZMod (p ^ (m + 1)))
  rw [map_mul, mul_smul, AuxNs2134.auxDef_12523, AuxNs2134.aux_sym_1545, aux_eq_lem_10466 X g, X.aux_eq_lem_3935 _ (.inl (of_zmod_lem_187 _ _ _ _)),
    aux_eq_lem_9323 _ (aux_le_lem_3628 h.ac.symm h.aux_sym_10091.symm)]

abbrev AuxNs1888 (p : ℕ) [Fact p.Prime] : Type := {q : (aux_sym_7932 p)ˣ × (aux_sym_7932 p)ˣ // (q.1 : aux_sym_7932 p) + q.2 = 1}

theorem aux_lem_22242 (h : AuxNs391 a b c d) : AuxNs2139 p (ι := AuxNs1888 p)
    (fun D x => X.a (aux_sym_6009 a (aux_sym_253 b) * aux_sym_6009 c (aux_sym_253 d)) • aux_sym_6521 X a c (aux_sym_192 (aux_sym_3702 q a b c d) (aux_sym_4184 0 c d (-1))) D x.1.1)
    fun D x => aux_sym_6521 X a c (aux_sym_192 (aux_sym_3702 q a b c d) (aux_sym_4184 0 c d 1)) D x.1.2 := by
  have comm : aux_sym_6009 a (aux_sym_253 b) * aux_sym_6009 c (aux_sym_253 d) = aux_sym_6009 c (aux_sym_253 d) * aux_sym_6009 a (aux_sym_253 b : aux_sym_7019 p m) := by
    refine Subtype.ext (LinearEquiv.ext fun v => ?_)
    simp only [aux_eq_lem_179, aux_eq_lem_14912, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.erase_ne h.ac, Finsupp.erase_ne h.ac.symm, Finsupp.single_eq_of_ne h.ad,
      Finsupp.single_eq_of_ne h.aux_sym_10091.symm, smul_eq_mul, mul_zero, add_zero]
    abel
  have base : AuxNs2139 p (ι := AuxNs1888 p)
      (fun D x => X.a (aux_sym_6009 c (aux_sym_253 d) * aux_sym_6009 a (aux_sym_253 b)) • aux_sym_6521 X c a (aux_sym_4184 0 c d (-1)) D x.1.1)
      fun D x => aux_sym_6521 X c a (aux_sym_4184 0 c d 1) D x.1.2 := by
    refine ((aux_lem_12235 X h.symm isUnit_one.neg _).smul _).trans ?_
    simp only [aux_lem_24365 X h.symm]
    exact (X.aux_lem_6295 h.cd).trans (aux_lem_12235 X h.symm isUnit_one _).symm
  have move : ∀ s D t, aux_sym_6521 X a c (aux_sym_192 (aux_sym_3702 q a b c d) (aux_sym_4184 0 c d s)) D t =
      X.a (aux_sym_3702 q a b c d) • aux_sym_6521 X c a (aux_sym_4184 0 c d s) D t := fun s D t => by
    rw [aux_sym_6521, aux_sym_6521, show aux_sym_105 c a = aux_sym_105 a c from add_comm _ _, aux_eq_lem_10466 X (aux_lem_28271 h),
      X.aux_eq_lem_3935 _ (.inl (of_zmod_lem_187 _ _ _ _))]
  simp only [move, smul_smul, ← map_mul, aux_lem_7562 h]
  simp only [map_mul X.a (aux_sym_3702 q a b c d), mul_smul, comm]
  exact base.smul fun _ _ => X.a (aux_sym_3702 q a b c d)

theorem zmod_lem_2 (h : AuxNs391 a b c d) (hi : i ≤ m) (t : (aux_sym_7932 p)ˣ) :
    aux_sym_6521 X a c (aux_sym_192 (aux_sym_3702 ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (aux_sym_4184 0 c d s)) D t ⊞₂ X.ζ (aux_sym_68 1 c d) =
      aux_sym_6521 X a c (aux_sym_4184 i a b s) D t ⊞₂ X.ζ (aux_sym_68 (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (aux_sym_68 1 c d) := by
  have fix : ∀ q, auxDef_4375 ((X.aux_decl_439 (aux_sym_105 a c)).tor p D t)⁻¹ • X.ζ (aux_sym_68 q c d) = X.ζ (aux_sym_68 q c d) := fun q =>
    aux_eq_lem_3495 (X.aux_lem_28082 (.inl aux_lem_30267) (aux_lem_5637 _)) D t
  have aux_sym_2866 : Disjoint (aux_sym_4184 i a b s) (aux_sym_68 ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) c d) :=
    (aux_lem_8484 h.cd).disjoint.symm.mono
      (le_inf (aux_le_lem_3628 h.ac.symm h.aux_sym_10091.symm) (aux_le_lem_3628 h.ad.symm h.aux_sym_2926.symm)) aux_le_lem_10159
  rw [← fix 1, ← fix (p ^ (m + 1 - i)), aux_sym_6521, aux_sym_6521, ← AuxNs723.aux_sym_7451, ← AuxNs723.aux_sym_7451, ← AuxNs723.aux_sym_7451,
    ← X.aux_eq_lem_8038 (.inl (of_zmod_lem_187 _ _ _ _)) (.inl aux_lem_30267) aux_sym_2866,
    X.aux_sym_8186.mod _ _ (.inl (aux_iff_lem_1092.2 (of_zmod_lem_187 _ _ _ _))) (.inl aux_lem_30267),
    X.aux_sym_8186.mod (_ ⊔ _) _ (.inl ((of_zmod_lem_187 _ _ _ _).sup aux_lem_30267)) (.inl aux_lem_30267), zmod_lem_159 h, zmod_lem_82 h hi, aux_eq_lem_11253 h,
    sup_assoc, sup_eq_right.2 aux_le_lem_10159]

theorem aux_eq_lem_2229 (h : AuxNs391 a b c d) : X.a (aux_sym_6009 a (aux_sym_253 b) * aux_sym_6009 c (aux_sym_253 d)) • X.ζ (aux_sym_68 q c d) = X.ζ (aux_sym_68 q c d) := by
  rw [X.aux_eq_lem_3935 _ (.inl aux_lem_30267), aux_lem_29333, aux_eq_lem_3832 h.cd, aux_eq_lem_9323 _ (aux_le_lem_3367 h.ac h.ad)]

theorem aux_lem_19276 (h : AuxNs391 a b c d) (hi : i ≤ m) : AuxNs2139 p (ι := AuxNs1888 p)
    (fun D x => X.a (aux_sym_6009 a (aux_sym_253 b)) • X.auxDef_12523 i a b (-1) D x.1.1 ⊞₂ X.ζ (aux_sym_68 (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (aux_sym_68 1 c d))
    fun D x => X.auxDef_12523 i a b 1 D x.1.2 ⊞₂ X.ζ (aux_sym_68 (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (aux_sym_68 1 c d) := by
  have r := (aux_lem_22242 X (q := p ^ i) h).box (AuxNs2139.aux_sym_169 fun _ _ => X.ζ (aux_sym_68 1 c d))
  conv at r => enter [2, D, x]; rw [← aux_eq_lem_2229 X h, ← AuxNs723.aux_sym_7451]
  simp only [zmod_lem_2 X h hi, AuxNs723.aux_sym_7451, aux_eq_lem_2229 X h] at r
  have l := (aux_lem_12235 X (i := i) h isUnit_one.neg fun x : AuxNs1888 p => x.1.1).smul
    fun _ _ => X.a (aux_sym_6009 a (aux_sym_253 b) * aux_sym_6009 c (aux_sym_253 d))
  simp only [aux_lem_24365 X h] at l
  exact ((l.symm.box (.aux_sym_169 _)).box (.aux_sym_169 _)).trans
    (r.trans (((aux_lem_12235 X h isUnit_one _).box (.aux_sym_169 _)).box (.aux_sym_169 _)))

def AuxNs3102 (a c d : ℕ) (x : Ω.F) : Prop := ∃ (A B : aux_sym_10453 p m) (n : AuxNs5727 Ω) (D : ℕ) (t : (aux_sym_7932 p)ˣ),
  (A.FG ∧ A ≤ hyp 1 c ⊓ hyp 1 d) ∧ (B.FG ∧ B ≤ hyp 1 c ⊓ hyp 1 d) ∧ n.up = X.ζ A ∧ n.aux_sym_9054 = X.ζ (hyp 1 a) ∧
    x = auxDef_4375 (n.tor p D t)⁻¹ • X.ζ B

theorem aux_lem_16763 (h : AuxNs391 a b c d) (t : (aux_sym_7932 p)ˣ) : AuxNs3102 X a c d (X.auxDef_12523 i a b s D t) :=
  ⟨_, _, X.aux_sym_1545 a, D, t, ⟨aux_lem_24599 _, le_inf (aux_le_lem_1322 (by simp [h.ac.symm])) (aux_le_lem_1322 (by simp [h.ad.symm]))⟩,
    ⟨of_zmod_lem_187 _ _ _ _, le_inf (aux_le_lem_3628 h.ac.symm h.aux_sym_10091.symm) (aux_le_lem_3628 h.ad.symm h.aux_sym_2926.symm)⟩,
    X.aux_eq_lem_13061 a, X.aux_eq_lem_3632 a, rfl⟩

theorem aux_lem_13817 (h : AuxNs391 a b c d) (t : (aux_sym_7932 p)ˣ) : AuxNs3102 X a c d (X.a (aux_sym_6009 a (aux_sym_253 b)) • X.auxDef_12523 i a b s D t) := by
  refine ⟨aux_sym_192 (aux_sym_6009 a (aux_sym_253 b)) (aux_sym_251 (aux_sym_253 a)), aux_sym_4184 i a b (s + 1), X.auxDef_9838 (aux_sym_6009 a (aux_sym_253 b)) (X.aux_sym_1545 a), D, t,
    ⟨aux_iff_lem_1092.2 (aux_lem_24599 _), ?_⟩,
    ⟨of_zmod_lem_187 _ _ _ _, le_inf (aux_le_lem_3628 h.ac.symm h.aux_sym_10091.symm) (aux_le_lem_3628 h.ad.symm h.aux_sym_2926.symm)⟩, ?_, ?_, ?_⟩
  · rw [aux_eq_lem_11027, aux_eq_lem_14912]
    exact le_inf (aux_le_lem_1322 (by simp [h.ac.symm, h.aux_sym_10091.symm]))
      (aux_le_lem_1322 (by simp [h.ad.symm, h.aux_sym_2926.symm]))
  · rw [← X.aux_eq_lem_3935 _ (.inl (aux_lem_24599 _)), ← X.aux_eq_lem_13061]; rfl
  · rw [← aux_eq_lem_9323 (aux_sym_253 b) (le_refl (hyp 1 a)), ← X.aux_eq_lem_3935 _ (.inr (aux_lem_33376 _ _)), ← X.aux_eq_lem_3632]; rfl
  · rw [AuxNs2134.auxDef_12523, aux_eq_lem_6103, X.aux_eq_lem_3935 _ (.inl (of_zmod_lem_187 _ _ _ _)), ← eq_of_zmod_lem_122 h.aux_sym_1303, one_smul]

variable {X} {x : Ω.F}

theorem aux_lem_13942 : AuxNs3202 (hyp 1 c ⊓ hyp 1 d : aux_sym_10453 p m) := (aux_lem_33376 _ _).aux_decl_208 (aux_lem_33376 _ _)

theorem AuxNs3102.aux_sym_10934 (h : AuxNs391 a b c d) (hx : AuxNs3102 X a c d x) :
    (X.aux_sym_9828 aux_lem_30267 aux_lem_13942 (aux_lem_8484 h.cd)).AuxNs5301 x := by
  obtain ⟨A, B, n, D, t, hA, hB, up, aux_sym_9054, rfl⟩ := hx
  have le := fun {N} => X.aux_sym_8186.toAuxStruct90.aux_lem_31647 (N := N) aux_lem_30267 aux_lem_13942 (aux_lem_8484 h.cd)
  refine AuxNs5727.AuxNs4985.aux_sym_10934 (AuxNs5727.AuxNs4985.aux_decl_130 (AuxNs5727.aux_lem_32259 ?_ ?_ _)) (le (.inl hB.1) (.inr hB.2))
  · exact up ▸ le (.inl hA.1) (.inr hA.2)
  · exact aux_sym_9054 ▸ X.aux_sym_8186.toAuxStruct90.aux_lem_2964 aux_lem_30267 aux_lem_13942 (aux_lem_8484 h.cd) (.inr (aux_lem_33376 _ _))
      (.inl (aux_le_lem_3367 h.ac h.ad))

theorem AuxNs3102.over (h : AuxNs391 a b c d) (hx : AuxNs3102 X a c d x) :
    ∀ l ∈ ({c, d} : Finset ℕ), X.Over {N | AuxNs6004 1 l N} x := fun l hl => by
  obtain ⟨A, B, n, D, t, hA, hB, up, aux_sym_9054, rfl⟩ := hx
  obtain ⟨le, ne⟩ : (hyp 1 c ⊓ hyp 1 d : aux_sym_10453 p m) ≤ hyp 1 l ∧ a ≠ l := by
    rcases Finset.mem_insert.1 hl with rfl | hl
    · exact ⟨inf_le_left, h.ac⟩
    · obtain rfl := Finset.mem_singleton.1 hl
      exact ⟨inf_le_right, h.ad⟩
  refine .aux_sym_303 (.aux_decl_130 (.aux_sym_262 ?_ ?_ _)) (.zeta (.inl ⟨hB.1, hB.2.trans le⟩))
  · exact up ▸ .zeta (.inl ⟨hA.1, hA.2.trans le⟩)
  · exact aux_sym_9054 ▸ .zeta (.inr ⟨aux_lem_33376 _ _, aux_iff_lem_1533.2 (Finsupp.single_eq_of_ne ne)⟩)

theorem aux_lem_32846 (h : AuxNs391 a b c d) (hi : i ≤ m) {x y : ℕ → ι → Ω.F} (hx : ∀ D l, AuxNs3102 X a c d (x D l))
    (hy : ∀ D l, AuxNs3102 X a c d (y D l))
    (r : AuxNs2139 p (fun D l => x D l ⊞₂ X.ζ (aux_sym_68 (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (aux_sym_68 1 c d))
      fun D l => y D l ⊞₂ X.ζ (aux_sym_68 (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (aux_sym_68 1 c d)) : AuxNs2139 p x y := by
  let n := X.aux_sym_9828 aux_lem_30267 aux_lem_13942 (aux_lem_8484 h.cd)
  have z : n.AuxNs5301 (X.ζ (aux_sym_68 (p ^ (m + 1 - i)) c d)) :=
    X.aux_sym_8186.toAuxStruct90.aux_lem_31647 aux_lem_30267 aux_lem_13942 (aux_lem_8484 h.cd) (.inl aux_lem_30267) (.inl aux_le_lem_10159)
  obtain ⟨e, he⟩ := AuxNs2139.aux_lem_114 n.aux_sym_2786 (fun D l => n.aux_sym_2786.aux_lem_29127 ((hx D l).aux_sym_10934 h) z)
    (fun D l => n.aux_sym_2786.aux_lem_29127 ((hy D l).aux_sym_10934 h) z) r
  refine ⟨e, he.mono fun D hD l => ?_⟩
  refine AuxNs2134.of_finset_i_sup_lem 1 {c, d} (j := fun _ => i) (fun _ _ => hi.trans m.le_succ) ((hx D l).over h) ((hy D l).over h) ?_
  exact zmod_finset_mem_lem_3 (p := p) (m := m) c d i ▸ hD l

variable (X) in
theorem aux_lem_17295 (hi : i ≤ m) (h : a ≠ b) : X.auxDef_1318 i a b := by
  obtain ⟨c, d, h⟩ := aux_exists_lem_25 h
  exact aux_lem_32846 h hi (fun _ _ => aux_lem_13817 X h _) (fun _ _ => aux_lem_16763 X h _) (aux_lem_19276 X h hi)

end aux_sym_4249.AuxNs4096.AuxNs2871
