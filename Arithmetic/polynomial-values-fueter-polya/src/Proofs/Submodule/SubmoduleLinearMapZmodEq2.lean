module

public import Proofs.Measure.MeasureSubmoduleLinearMap8
public import Proofs.Submodule.SubmoduleLinearMapZmod

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs2871
open aux_sym_4249.aux_sym_1256
variable {p m : ℕ} [Fact p.Prime] {a b c d i : ℕ} {k : ℕ →₀ ℤ} {N N' : aux_sym_10453 p m} {u v : aux_sym_7019 p m}
  {s q : ZMod (p ^ (m + 1))}

theorem aux_eq_lem_179 (g g' : aux_sym_2902 p m) (v : aux_sym_7019 p m) : (g * g').1 v = g.1 (g'.1 v) := rfl

theorem aux_eq_lem_11027 (g : aux_sym_2902 p m) (v : aux_sym_7019 p m) : aux_sym_192 g (aux_sym_251 v) = aux_sym_251 (g.1 v) := by
  rw [aux_sym_251, aux_eq_lem_332, Set.image_singleton]

theorem aux_eq_lem_5359 (u : aux_sym_7019 p m) (h : v a = 0) : (aux_sym_6009 a u).1 v = v := by rw [aux_eq_lem_14912, h, zero_smul, add_zero]

theorem aux_eq_lem_9323 (u : aux_sym_7019 p m) (h : N ≤ hyp 1 a) : aux_sym_192 (aux_sym_6009 a u) N = N := by
  ext v
  refine ⟨?_, fun aux_sym_6589 => ⟨v, aux_sym_6589, aux_eq_lem_5359 u (aux_iff_lem_1533.1 (h aux_sym_6589))⟩⟩
  rintro ⟨w, hw, rfl⟩
  exact (aux_eq_lem_5359 u (aux_iff_lem_1533.1 (h hw))).symm ▸ hw

theorem aux_eq_lem_1855 (a : ℕ) (u : aux_sym_7019 p m) : aux_sym_6009 a (-u) = (aux_sym_6009 a u)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← aux_eq_lem_789, neg_add_cancel, aux_eq_lem_4014])

theorem aux_eq_lem_2272 (h : ∀ v ∈ N, v a • u.erase a ∈ N) : aux_sym_192 (aux_sym_6009 a u) N = N := by
  refine le_antisymm ?_ fun v aux_sym_6589 => ⟨(aux_sym_6009 a (-u)).1 v, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact N.add_mem hw (h w hw)
  · rw [aux_eq_lem_14912, Finsupp.erase_neg, smul_neg]
    exact N.add_mem aux_sym_6589 (N.neg_mem (h v aux_sym_6589))
  · change (aux_sym_6009 a u * aux_sym_6009 a (-u)).1 v = v
    rw [aux_eq_lem_1855, mul_inv_cancel]; rfl

theorem aux_iff_lem_519 {w : ℤ} : v ∈ finsuppDef_46 p m k w ↔ ∀ l, k l ≠ w → v l = 0 := Finsupp.mem_supported' _ _

theorem aux_lem_25150 (h : k b = k a) (q : ZMod (p ^ (m + 1))) :
    AuxNs1569 (aux_sym_6009 a (q • aux_sym_253 b : aux_sym_7019 p m)) k k := fun w => by
  refine aux_eq_lem_2272 fun v aux_sym_6589 => aux_iff_lem_519.2 fun l hl => ?_
  by_cases ha : k a = w
  · have : l ≠ b := fun e => hl (by rw [e, h, ha])
    simp [Finsupp.erase_apply, this]
  · simp [aux_iff_lem_519.1 aux_sym_6589 a ha]

theorem aux_lem_14350 {w : ℤ} (h : N ≤ finsuppDef_46 p m k w) : AuxNs5223 k N :=
  le_antisymm (le_iSup_of_le w (le_inf le_rfl h)) (iSup_le fun _ => inf_le_left)

theorem aux_lem_3527 (h : AuxNs5223 k N) (h' : AuxNs5223 k N') : AuxNs5223 k (N ⊔ N') := by
  refine le_antisymm (sup_le ?_ ?_) (iSup_le fun _ => inf_le_left)
  · exact h.le.trans (iSup_mono fun _ => inf_le_inf_right _ le_sup_left)
  · exact h'.le.trans (iSup_mono fun _ => inf_le_inf_right _ le_sup_right)

theorem finsupp_lem_43 (h : N ≤ hyp 1 a) : AuxNs5223 (Finsupp.single a 1) N := by
  refine aux_lem_14350 (w := 0) fun v aux_sym_6589 => aux_iff_lem_519.2 fun l hl => ?_
  obtain rfl : a = l := by_contra fun e => hl (Finsupp.single_eq_of_ne (Ne.symm e))
  exact aux_iff_lem_1533.1 (h aux_sym_6589)

theorem aux_lem_21669 (k : ℕ →₀ ℤ) (q : ZMod (p ^ (m + 1))) (a : ℕ) : AuxNs5223 k (aux_sym_251 (q • aux_sym_253 a : aux_sym_7019 p m)) := by
  refine aux_lem_14350 (w := k a) ((Submodule.span_singleton_le_iff_mem _ _).2 (aux_iff_lem_519.2 fun l hl => ?_))
  have : l ≠ a := fun e => hl (by rw [e])
  simp [this]

theorem aux_lem_2620 (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : aux_sym_4184 i a b s =
    aux_sym_251 ((p : ZMod (p ^ (m + 1))) ^ i • (aux_sym_253 a + s • aux_sym_253 b)) ⊔ aux_sym_251 ((p : ZMod (p ^ (m + 1))) ^ (i + 1) • aux_sym_253 b) := by
  simp only [aux_sym_4184, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

theorem aux_lem_24599 (v : aux_sym_7019 p m) : (aux_sym_251 v).FG := Submodule.fg_span_singleton v
theorem of_zmod_lem_187 (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : (aux_sym_4184 i a b s).FG := (aux_lem_24599 _).sup (aux_lem_24599 _)
theorem aux_le_lem_1322 (h : v c = 0) : aux_sym_251 v ≤ hyp 1 c := (Submodule.span_singleton_le_iff_mem _ _).2 (aux_iff_lem_1533.2 h)
theorem aux_le_lem_3628 (ha : c ≠ a) (hb : c ≠ b) : aux_sym_4184 i a b s ≤ hyp 1 c :=
  sup_le (aux_le_lem_1322 (by simp [ha, hb])) (aux_le_lem_1322 (by simp [hb]))

theorem zmod_lem_41 (k : ℕ →₀ ℤ) : AuxNs5223 k (aux_sym_4184 i a b (0 : ZMod (p ^ (m + 1)))) := by
  rw [aux_lem_2620, zero_smul, add_zero]
  exact aux_lem_3527 (aux_lem_21669 _ _ _) (aux_lem_21669 _ _ _)

theorem eq_of_zmod_lem_122 (h : a ≠ b) (s q : ZMod (p ^ (m + 1))) :
    aux_sym_192 (aux_sym_6009 a (q • aux_sym_253 b)) (aux_sym_4184 i a b s) = aux_sym_4184 i a b (s + q) := by
  have e : (aux_sym_253 a + s • aux_sym_253 b : aux_sym_7019 p m) a = 1 := by simp [h]
  rw [aux_lem_2620, aux_lem_2620, aux_eq_lem_7283, aux_eq_lem_11027, aux_eq_lem_11027, map_smul, map_smul, aux_eq_lem_5359 (v := aux_sym_253 b) _ (by simp [h]), aux_eq_lem_14912, e,
    one_smul, Finsupp.erase_of_notMem_support (by simp [h]), add_smul, add_assoc]

def aux_sym_68 (q : ZMod (p ^ (m + 1))) (c d : ℕ) : aux_sym_10453 p m := aux_sym_251 (q • aux_sym_253 c) ⊔ aux_sym_251 (q • aux_sym_253 d)

theorem aux_lem_30267 : (aux_sym_68 q c d).FG := (aux_lem_24599 _).sup (aux_lem_24599 _)
theorem aux_lem_5637 (k : ℕ →₀ ℤ) : AuxNs5223 k (aux_sym_68 q c d) := aux_lem_3527 (aux_lem_21669 _ _ _) (aux_lem_21669 _ _ _)
theorem aux_le_lem_3367 (hc : a ≠ c) (hd : a ≠ d) : aux_sym_68 q c d ≤ hyp 1 a :=
  sup_le (aux_le_lem_1322 (by simp [hc])) (aux_le_lem_1322 (by simp [hd]))
theorem zmod_iff_lem_19 {w : aux_sym_7019 p m} : w ∈ aux_sym_251 u ⊔ aux_sym_251 v ↔ ∃ x y : ZMod (p ^ (m + 1)), x • u + y • v = w := by
  rw [← Submodule.span_insert, Submodule.mem_span_pair]
theorem aux_le_lem_10159 : aux_sym_68 q c d ≤ aux_sym_68 1 c d := by
  simp only [aux_sym_68, one_smul]
  exact sup_le_sup (Submodule.span_singleton_smul_le _ _ _) (Submodule.span_singleton_smul_le _ _ _)

theorem aux_iff_lem_543 (h : c ≠ d) : v ∈ aux_sym_68 1 c d ↔ v c • aux_sym_253 c + v d • aux_sym_253 d = v := by
  simp only [aux_sym_68, one_smul, zmod_iff_lem_19]
  refine ⟨?_, fun e => ⟨_, _, e⟩⟩
  rintro ⟨x, y, rfl⟩
  simp [h, h.symm]

theorem aux_lem_8484 (h : c ≠ d) : IsCompl (aux_sym_68 1 c d : aux_sym_10453 p m) (hyp 1 c ⊓ hyp 1 d) := by
  refine ⟨Submodule.disjoint_def.2 fun v aux_sym_6589 hv' => ?_, codisjoint_iff_le_sup.2 fun v _ => ?_⟩
  · rw [← (aux_iff_lem_543 h).1 aux_sym_6589, aux_iff_lem_1533.1 hv'.1, aux_iff_lem_1533.1 hv'.2, zero_smul, zero_smul, add_zero]
  · refine Submodule.mem_sup.2 ⟨v c • aux_sym_253 c + v d • aux_sym_253 d, ?_, v - (v c • aux_sym_253 c + v d • aux_sym_253 d), ⟨?_, ?_⟩, by abel⟩
    · exact (aux_iff_lem_543 h).2 (by simp [h, h.symm])
    · exact aux_iff_lem_1533.2 (by simp [h])
    · exact aux_iff_lem_1533.2 (by simp [h.symm])

theorem zmod_finset_mem_lem_3 (c d i : ℕ) : (aux_sym_68 ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) c d : aux_sym_10453 p m) =
    ⨆ l ∈ ({c, d} : Finset ℕ), aux_decl_292 (aux_sym_1256.aux_sym_53 1 l) i := by
  rw [Finset.iSup_insert, Finset.iSup_singleton]; rfl

theorem aux_eq_lem_3832 (h : c ≠ d) : aux_sym_192 (aux_sym_6009 c (aux_sym_253 d)) (aux_sym_68 q c d) = aux_sym_68 q c d := by
  refine aux_eq_lem_2272 fun v aux_sym_6589 => ?_
  obtain ⟨x, y, rfl⟩ := zmod_iff_lem_19.1 aux_sym_6589
  exact zmod_iff_lem_19.2 ⟨0, x, by simp [h]⟩

structure AuxNs391 (a b c d : ℕ) : Prop where
  aux_sym_1303 : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  aux_sym_10091 : b ≠ c
  aux_sym_2926 : b ≠ d
  cd : c ≠ d

theorem AuxNs391.symm (h : AuxNs391 a b c d) : AuxNs391 c d a b := ⟨h.cd, h.ac.symm, h.aux_sym_10091.symm, h.ad.symm, h.aux_sym_2926.symm, h.aux_sym_1303⟩
theorem aux_exists_lem_25 (h : a ≠ b) : ∃ c d, AuxNs391 a b c d :=
  ⟨a + b + 1, a + b + 2, h, by omega, by omega, by omega, by omega, by omega⟩

def aux_sym_3702 (q : ZMod (p ^ (m + 1))) (a b c d : ℕ) : aux_sym_2902 p m := aux_sym_6009 c (q • aux_sym_253 a) * aux_sym_6009 d (q • aux_sym_253 b)

theorem aux_eq_lem_15844 (h : AuxNs391 a b c d) (v : aux_sym_7019 p m) :
    (aux_sym_3702 q a b c d).1 v = v + (v c * q) • aux_sym_253 a + (v d * q) • aux_sym_253 b := by
  obtain ⟨aux_sym_1303, ac, ad, aux_sym_10091, aux_sym_2926, cd⟩ := h
  rw [aux_sym_3702, aux_eq_lem_179, aux_eq_lem_14912, aux_eq_lem_14912, Finsupp.erase_of_notMem_support (by simp [aux_sym_2926.symm]),
    Finsupp.erase_of_notMem_support (by simp [ac.symm])]
  have e : (v + v d • q • aux_sym_253 b : aux_sym_7019 p m) c = v c := by simp [aux_sym_10091.symm]
  rw [e, mul_smul, mul_smul, add_right_comm]

theorem aux_lem_7562 (h : AuxNs391 a b c d) :
    aux_sym_6009 a (aux_sym_253 b) * aux_sym_6009 c (aux_sym_253 d) * aux_sym_3702 q a b c d = aux_sym_3702 q a b c d * (aux_sym_6009 a (aux_sym_253 b) * aux_sym_6009 c (aux_sym_253 d)) := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  simp only [aux_eq_lem_179, aux_eq_lem_15844 h, aux_eq_lem_14912]
  obtain ⟨aux_sym_1303, ac, ad, aux_sym_10091, aux_sym_2926, cd⟩ := h
  rw [Finsupp.erase_of_notMem_support (f := aux_sym_253 b) (by simp [aux_sym_1303]),
    Finsupp.erase_of_notMem_support (f := aux_sym_253 d) (by simp [cd])]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, ac, aux_sym_10091, aux_sym_2926, aux_sym_1303.symm,
    ad.symm, cd.symm, ite_true, ite_false, smul_eq_mul]
  module

theorem zmod_lem_161 (h : AuxNs391 a b c d) : aux_sym_192 (aux_sym_3702 ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (aux_sym_4184 0 c d s) =
    aux_sym_251 ((p : ZMod (p ^ (m + 1))) ^ i • (aux_sym_253 a + s • aux_sym_253 b) + (aux_sym_253 c + s • aux_sym_253 d)) ⊔
      aux_sym_251 ((p : ZMod (p ^ (m + 1))) ^ (i + 1) • aux_sym_253 b + (p : ZMod (p ^ (m + 1))) • aux_sym_253 d) := by
  rw [aux_lem_2620, aux_eq_lem_7283, aux_eq_lem_11027, aux_eq_lem_11027, aux_eq_lem_15844 h, aux_eq_lem_15844 h]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, h.cd, h.cd.symm, ite_true, ite_false,
    smul_eq_mul]
  congr 2 <;> module

theorem zmod_lem_130 (h : AuxNs391 a b c d) :
    ((aux_sym_192 (aux_sym_3702 ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (aux_sym_4184 0 c d s)).map (aux_sym_3763 c)).map (aux_sym_3763 d) = aux_sym_4184 i a b s := by
  rw [zmod_lem_161 h, aux_lem_2620]
  simp only [Submodule.map_sup, aux_sym_251, Submodule.map_span, Set.image_singleton]
  obtain ⟨aux_sym_1303, ac, ad, aux_sym_10091, aux_sym_2926, cd⟩ := h
  congr 3 <;> simp [aux_sym_3763, ac.symm, ad.symm, aux_sym_10091.symm, aux_sym_2926.symm, cd, cd.symm]
  abel

theorem aux_eq_lem_9092 (h : v ∈ N) : aux_sym_251 (u + v) ⊔ N = aux_sym_251 u ⊔ N := by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;>
    rw [Submodule.span_singleton_le_iff_mem]
  · exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self _) h
  · simpa using Submodule.add_mem_sup (Submodule.mem_span_singleton_self (u + v)) (N.neg_mem h)

theorem zmod_lem_159 (h : AuxNs391 a b c d) :
    aux_sym_192 (aux_sym_3702 ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (aux_sym_4184 0 c d s) ⊔ aux_sym_68 1 c d = aux_sym_4184 i a b s ⊔ aux_sym_68 1 c d := by
  rw [zmod_lem_161 h, aux_lem_2620, sup_sup_distrib_right, sup_sup_distrib_right (c := aux_sym_68 1 c d), aux_eq_lem_9092, aux_eq_lem_9092]
  · exact zmod_iff_lem_19.2 ⟨0, p, by simp⟩
  · exact zmod_iff_lem_19.2 ⟨1, s, by simp⟩

theorem zmod_lem_78 (hi : i ≤ m + 1) (h : q * (p : ZMod (p ^ (m + 1))) ^ i = 0) :
    (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) ∣ q := by
  have hp : p.Prime := Fact.out
  obtain ⟨x, rfl⟩ := ZMod.natCast_zmod_surjective q
  rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, ← Nat.sub_add_cancel hi, pow_add,
    Nat.mul_dvd_mul_iff_right (pow_pos hp.pos i)] at h
  exact_mod_cast Nat.cast_dvd_cast (α := ZMod (p ^ (m + 1))) h

theorem aux_eq_zero_lem_1311 (hi : i ≤ m + 1) : (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * p ^ i = 0 := by
  rw [← pow_add, Nat.sub_add_cancel hi, ← Nat.cast_pow, ZMod.natCast_self]

theorem zmod_lem_82 (h : AuxNs391 a b c d) (hi : i ≤ m) :
    aux_sym_192 (aux_sym_3702 ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (aux_sym_4184 0 c d s) ⊓ aux_sym_68 1 c d =
      aux_sym_68 ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) c d := by
  have z := aux_eq_zero_lem_1311 (p := p) (hi.trans m.le_succ)
  have e : (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) = p ^ (m - i) * p := by rw [← pow_succ, Nat.sub_add_comm hi]
  rw [zmod_lem_161 h]
  refine le_antisymm ?_ (le_inf (sup_le ?_ ?_) aux_le_lem_10159)
  · rintro v ⟨aux_sym_6589, hC⟩
    obtain ⟨x, y, rfl⟩ := zmod_iff_lem_19.1 aux_sym_6589
    have ha := aux_iff_lem_1533.1 (aux_le_lem_3367 h.ac h.ad hC)
    have hb := aux_iff_lem_1533.1 (aux_le_lem_3367 h.aux_sym_10091 h.aux_sym_2926 hC)
    obtain ⟨aux_sym_1303, ac, ad, aux_sym_10091, aux_sym_2926, cd⟩ := h
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, aux_sym_1303, aux_sym_1303.symm, ac.symm,
      ad.symm, aux_sym_10091.symm, aux_sym_2926.symm, ite_true, ite_false, smul_eq_mul] at ha hb
    have ha' : x * p ^ i = 0 := by linear_combination ha
    have hb' : (x * s + y * p) * p ^ i = 0 := by linear_combination hb
    obtain ⟨x', hx⟩ := zmod_lem_78 (hi.trans m.le_succ) ha'
    obtain ⟨y', hy⟩ := zmod_lem_78 (hi.trans m.le_succ) hb'
    refine zmod_iff_lem_19.2 ⟨x', y', ?_⟩
    linear_combination (norm := module) -hx • aux_sym_253 c - hy • aux_sym_253 d - ha' • aux_sym_253 a - hb' • aux_sym_253 b
  · refine (Submodule.span_singleton_le_iff_mem _ _).2 (zmod_iff_lem_19.2 ⟨p ^ (m + 1 - i), -(s * p ^ (m - i)), ?_⟩)
    rw [e] at z ⊢
    linear_combination (norm := module) z • aux_sym_253 a
  · refine (Submodule.span_singleton_le_iff_mem _ _).2 (zmod_iff_lem_19.2 ⟨0, p ^ (m - i), ?_⟩)
    rw [e] at z ⊢
    linear_combination (norm := module) z • aux_sym_253 b

theorem aux_eq_lem_11253 (h : AuxNs391 a b c d) : (aux_sym_4184 i a b s ⊔ aux_sym_68 q c d) ⊓ aux_sym_68 1 c d = aux_sym_68 q c d := by
  have e : aux_sym_4184 i a b s ⊓ aux_sym_68 1 c d = ⊥ := ((aux_lem_8484 h.cd).disjoint.symm.mono_left
    (le_inf (aux_le_lem_3628 h.ac.symm h.aux_sym_10091.symm) (aux_le_lem_3628 h.ad.symm h.aux_sym_2926.symm))).eq_bot
  rw [sup_comm, sup_inf_assoc_of_le _ aux_le_lem_10159, e, sup_bot_eq]

end aux_sym_4249.AuxNs4096.AuxNs2871
