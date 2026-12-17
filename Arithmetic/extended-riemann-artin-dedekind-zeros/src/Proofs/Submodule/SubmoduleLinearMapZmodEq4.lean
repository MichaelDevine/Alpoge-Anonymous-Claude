module

public import Proofs.Measure.MeasureSubmoduleLinearMap17
public import Proofs.Submodule.SubmoduleZmodPrime5
import Proofs.Submodule.SubmoduleLinearMapZmodIff2

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs2871
open aux_sym_4249.aux_sym_1256
variable {p m : ℕ} [Fact p.Prime] {a b c d i : ℕ} {k : ℕ →₀ ℤ} {N N' : aux_sym_10453 p m} {u v : aux_sym_7019 p m}
  {s q : ZMod (p ^ (m + 1))}

theorem aux_eq_lem_179 (g g' : aux_sym_2902 p m) (v : aux_sym_7019 p m) : (g * g').1 v = g.1 (g'.1 v) := rfl

theorem aux_eq_lem_11027 (g : aux_sym_2902 p m) (v : aux_sym_7019 p m) : aux_sym_192 g (aux_sym_251 v) = aux_sym_251 (g.1 v) := AuxNs4096.aux_eq_lem_11027 g v

private theorem aux_eq_lem_12545 (h : ∀ v ∈ N, v a • u.erase a ∈ N) : aux_sym_192 (aux_sym_6009 a u) N = N :=
  aux_eq_lem_7756 fun v => ⟨fun aux_sym_6589 => by simpa [aux_eq_lem_14912] using N.sub_mem aux_sym_6589 (h _ aux_sym_6589),
    fun aux_sym_6589 => N.add_mem aux_sym_6589 (h v aux_sym_6589)⟩

theorem aux_eq_lem_9323 (u : aux_sym_7019 p m) (h : N ≤ hyp 1 a) : aux_sym_192 (aux_sym_6009 a u) N = N :=
  aux_eq_lem_12545 fun v aux_sym_6589 => by simp [aux_iff_lem_1533.1 (h aux_sym_6589)]

theorem aux_eq_lem_2272 (h : ∀ v ∈ N, v a • u.erase a ∈ N) : aux_sym_192 (aux_sym_6009 a u) N = N := aux_eq_lem_12545 h

theorem aux_lem_25150 (h : k b = k a) (q : ZMod (p ^ (m + 1))) :
    AuxNs1569 (aux_sym_6009 a (q • aux_sym_253 b : aux_sym_7019 p m)) k k :=
  AuxNs4096.aux_lem_25150 (aux_iff_lem_519.2 fun l hl => by
    rcases eq_or_ne l b with rfl | hb
    · exact absurd h hl
    · simp [Finsupp.erase_apply, Finsupp.single_apply, hb.symm])

theorem aux_lem_14350 {w : ℤ} (h : N ≤ finsuppDef_46 p m k w) : AuxNs5223 k N := AuxNs4096.aux_lem_14350 h

theorem aux_lem_3527 (h : AuxNs5223 k N) (h' : AuxNs5223 k N') : AuxNs5223 k (N ⊔ N') :=
  le_antisymm (sup_le (h.le.trans (iSup_mono fun _ => inf_le_inf_right _ le_sup_left))
    (h'.le.trans (iSup_mono fun _ => inf_le_inf_right _ le_sup_right)))
    (iSup_le fun _ => inf_le_left)

theorem finsupp_lem_43 (h : N ≤ hyp 1 a) : AuxNs5223 (Finsupp.single a 1) N :=
  aux_lem_14350 (w := 0) fun v aux_sym_6589 => aux_iff_lem_519.2 fun l hl => by
    have := aux_iff_lem_1533.1 (h aux_sym_6589)
    by_cases e : a = l <;> simp_all [Finsupp.single_apply]

theorem aux_lem_21669 (k : ℕ →₀ ℤ) (q : ZMod (p ^ (m + 1))) (a : ℕ) :
    AuxNs5223 k (aux_sym_251 (q • aux_sym_253 a : aux_sym_7019 p m)) :=
  aux_lem_14350 ((Submodule.span_singleton_le_iff_mem _ _).2
    (Submodule.smul_mem _ q (Finsupp.single_mem_supported _ _ (rfl : k a = k a))))

theorem aux_lem_2620 (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : aux_sym_4184 i a b s =
    aux_sym_251 ((p : ZMod (p ^ (m + 1))) ^ i • (aux_sym_253 a + s • aux_sym_253 b)) ⊔
      aux_sym_251 ((p : ZMod (p ^ (m + 1))) ^ (i + 1) • aux_sym_253 b) := by
  simp only [aux_sym_4184, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

theorem aux_lem_24599 (v : aux_sym_7019 p m) : (aux_sym_251 v).FG := Submodule.fg_span_singleton v
theorem of_zmod_lem_187 (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : (aux_sym_4184 i a b s).FG := (aux_lem_24599 _).sup (aux_lem_24599 _)
theorem aux_le_lem_1322 (h : v c = 0) : aux_sym_251 v ≤ hyp 1 c :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (aux_iff_lem_1533.2 h)
theorem aux_le_lem_3628 (ha : c ≠ a) (hb : c ≠ b) : aux_sym_4184 i a b s ≤ hyp 1 c :=
  sup_le (aux_le_lem_1322 (by simp [Finsupp.single_apply, ha.symm, hb.symm]))
    (aux_le_lem_1322 (by simp [Finsupp.single_apply, hb.symm]))

theorem zmod_lem_41 (k : ℕ →₀ ℤ) : AuxNs5223 k (aux_sym_4184 i a b (0 : ZMod (p ^ (m + 1)))) := by
  rw [aux_lem_2620, zero_smul, add_zero]
  exact aux_lem_3527 (aux_lem_21669 _ _ _) (aux_lem_21669 _ _ _)

theorem eq_of_zmod_lem_122 (h : a ≠ b) (s q : ZMod (p ^ (m + 1))) :
    aux_sym_192 (aux_sym_6009 a (q • aux_sym_253 b)) (aux_sym_4184 i a b s) = aux_sym_4184 i a b (s + q) := by
  rw [aux_lem_2620, aux_lem_2620, aux_eq_lem_7283, aux_eq_lem_11027, aux_eq_lem_11027]
  congr 2 <;> simp [aux_eq_lem_14912, Finsupp.erase_single_ne h, Finsupp.single_apply, h, h.symm] <;>
    module

def aux_sym_68 (q : ZMod (p ^ (m + 1))) (c d : ℕ) : aux_sym_10453 p m := aux_sym_251 (q • aux_sym_253 c) ⊔ aux_sym_251 (q • aux_sym_253 d)

theorem aux_lem_30267 : (aux_sym_68 q c d).FG := (aux_lem_24599 _).sup (aux_lem_24599 _)
theorem aux_lem_5637 (k : ℕ →₀ ℤ) : AuxNs5223 k (aux_sym_68 q c d) :=
  aux_lem_3527 (aux_lem_21669 _ _ _) (aux_lem_21669 _ _ _)
theorem aux_le_lem_3367 (hc : a ≠ c) (hd : a ≠ d) : aux_sym_68 q c d ≤ hyp 1 a :=
  sup_le (aux_le_lem_1322 (by simp [Finsupp.single_apply, hc.symm]))
    (aux_le_lem_1322 (by simp [Finsupp.single_apply, hd.symm]))
theorem zmod_iff_lem_19 {w : aux_sym_7019 p m} :
    w ∈ aux_sym_251 u ⊔ aux_sym_251 v ↔ ∃ x y : ZMod (p ^ (m + 1)), x • u + y • v = w := by
  rw [← Submodule.mem_span_pair, Submodule.span_insert]
theorem aux_le_lem_10159 : aux_sym_68 q c d ≤ aux_sym_68 1 c d := by
  simp only [aux_sym_68, one_smul]
  exact sup_le_sup (Submodule.span_singleton_smul_le _ _ _) (Submodule.span_singleton_smul_le _ _ _)

theorem aux_iff_lem_543 (h : c ≠ d) : v ∈ aux_sym_68 1 c d ↔ v c • aux_sym_253 c + v d • aux_sym_253 d = v := by
  rw [aux_sym_68, zmod_iff_lem_19]
  refine ⟨?_, fun e => ⟨_, _, by simpa using e⟩⟩
  rintro ⟨x, y, rfl⟩
  simp [Finsupp.single_apply, h, h.symm]

theorem aux_lem_8484 (h : c ≠ d) : IsCompl (aux_sym_68 1 c d : aux_sym_10453 p m) (hyp 1 c ⊓ hyp 1 d) := by
  refine ⟨Submodule.disjoint_def.2 fun v aux_sym_6589 hv' => ?_,
    codisjoint_iff.2 (Submodule.eq_top_iff'.2 fun v => ?_)⟩
  · obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hv'
    rw [← (aux_iff_lem_543 h).1 aux_sym_6589, aux_iff_lem_1533.1 h1, aux_iff_lem_1533.1 h2]
    simp
  · refine Submodule.mem_sup.2 ⟨v c • aux_sym_253 c + v d • aux_sym_253 d, (aux_iff_lem_543 h).2 ?_,
      v - (v c • aux_sym_253 c + v d • aux_sym_253 d), Submodule.mem_inf.2 ⟨aux_iff_lem_1533.2 ?_, aux_iff_lem_1533.2 ?_⟩,
      add_sub_cancel _ _⟩ <;> simp [Finsupp.single_apply, h, h.symm]

theorem zmod_finset_mem_lem_3 (c d i : ℕ) : (aux_sym_68 ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) c d : aux_sym_10453 p m) =
    ⨆ l ∈ ({c, d} : Finset ℕ), aux_decl_292 (aux_sym_1256.aux_sym_53 1 l) i := by
  rw [Finset.iSup_insert, Finset.iSup_singleton]
  rfl

theorem aux_eq_lem_3832 (h : c ≠ d) : aux_sym_192 (aux_sym_6009 c (aux_sym_253 d)) (aux_sym_68 q c d) = aux_sym_68 q c d :=
  aux_eq_lem_2272 fun v aux_sym_6589 => by
    obtain ⟨x, y, rfl⟩ := zmod_iff_lem_19.1 aux_sym_6589
    refine Submodule.mem_sup_right (Submodule.mem_span_singleton.2 ⟨x, ?_⟩)
    simp [Finsupp.erase_single_ne h, Finsupp.single_apply, h.symm]

structure AuxNs391 (a b c d : ℕ) : Prop where
  aux_sym_1303 : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  aux_sym_10091 : b ≠ c
  aux_sym_2926 : b ≠ d
  cd : c ≠ d

theorem AuxNs391.symm (h : AuxNs391 a b c d) : AuxNs391 c d a b :=
  ⟨h.cd, h.ac.symm, h.aux_sym_10091.symm, h.ad.symm, h.aux_sym_2926.symm, h.aux_sym_1303⟩
theorem aux_exists_lem_25 (h : a ≠ b) : ∃ c d, AuxNs391 a b c d :=
  ⟨a + b + 1, a + b + 2, by constructor <;> omega⟩

private theorem AuxNs391.aux_sym_82 (h : AuxNs391 a b c d) : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    b ≠ a ∧ c ≠ a ∧ d ≠ a ∧ c ≠ b ∧ d ≠ b ∧ d ≠ c := by
  obtain ⟨_, _, _, _, _, _⟩ := h
  omega

def aux_sym_3702 (q : ZMod (p ^ (m + 1))) (a b c d : ℕ) : aux_sym_2902 p m := aux_sym_6009 c (q • aux_sym_253 a) * aux_sym_6009 d (q • aux_sym_253 b)

theorem aux_eq_lem_15844 (h : AuxNs391 a b c d) (v : aux_sym_7019 p m) :
    (aux_sym_3702 q a b c d).1 v = v + (v c * q) • aux_sym_253 a + (v d * q) • aux_sym_253 b := by
  simp [aux_sym_3702, aux_eq_lem_179, aux_eq_lem_14912, Finsupp.erase_single_ne, Finsupp.single_apply, h.aux_sym_82]
  module

theorem aux_lem_7562 (h : AuxNs391 a b c d) :
    aux_sym_6009 a (aux_sym_253 b) * aux_sym_6009 c (aux_sym_253 d) * aux_sym_3702 q a b c d =
      aux_sym_3702 q a b c d * (aux_sym_6009 a (aux_sym_253 b) * aux_sym_6009 c (aux_sym_253 d)) := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  simp only [aux_eq_lem_179, aux_eq_lem_15844 h, aux_eq_lem_14912, Finsupp.erase_single_ne, Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne, smul_eq_mul, mul_one,
    mul_zero, add_zero, h.aux_sym_82, ne_eq, not_false_eq_true]
  module

theorem zmod_lem_161 (h : AuxNs391 a b c d) :
    aux_sym_192 (aux_sym_3702 ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (aux_sym_4184 0 c d s) =
    aux_sym_251 ((p : ZMod (p ^ (m + 1))) ^ i • (aux_sym_253 a + s • aux_sym_253 b) + (aux_sym_253 c + s • aux_sym_253 d)) ⊔
      aux_sym_251 ((p : ZMod (p ^ (m + 1))) ^ (i + 1) • aux_sym_253 b + (p : ZMod (p ^ (m + 1))) • aux_sym_253 d) := by
  rw [aux_lem_2620, aux_eq_lem_7283, aux_eq_lem_11027, aux_eq_lem_11027, aux_eq_lem_15844 h, aux_eq_lem_15844 h]
  congr 2 <;> simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, h.aux_sym_82, ne_eq,
    not_false_eq_true] <;> module

theorem zmod_lem_130 (h : AuxNs391 a b c d) :
    ((aux_sym_192 (aux_sym_3702 ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (aux_sym_4184 0 c d s)).map (aux_sym_3763 c)).map (aux_sym_3763 d) =
      aux_sym_4184 i a b s := by
  rw [zmod_lem_161 h, aux_lem_2620]
  simp only [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  congr 3 <;> simp [aux_sym_3763, Finsupp.single_apply, h.aux_sym_82] <;> module

theorem aux_eq_lem_9092 (h : v ∈ N) : aux_sym_251 (u + v) ⊔ N = aux_sym_251 u ⊔ N :=
  le_antisymm
    (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2
      (Submodule.add_mem_sup (Submodule.mem_span_singleton_self u) h)) le_sup_right)
    (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 (by
      simpa using Submodule.sub_mem_sup (Submodule.mem_span_singleton_self (u + v)) h))
      le_sup_right)

theorem zmod_lem_159 (h : AuxNs391 a b c d) :
    aux_sym_192 (aux_sym_3702 ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (aux_sym_4184 0 c d s) ⊔ aux_sym_68 1 c d =
      aux_sym_4184 i a b s ⊔ aux_sym_68 1 c d := by
  have h1 : aux_sym_253 c + s • aux_sym_253 d ∈ aux_sym_68 1 c d := zmod_iff_lem_19.2 ⟨1, s, by simp⟩
  have h2 : (p : ZMod (p ^ (m + 1))) • aux_sym_253 d ∈ aux_sym_68 1 c d :=
    zmod_iff_lem_19.2 ⟨0, p, by rw [zero_smul, zero_add]; exact congrArg _ (one_smul _ _)⟩
  rw [zmod_lem_161 h, aux_lem_2620, sup_assoc, aux_eq_lem_9092 h2, sup_left_comm, aux_eq_lem_9092 h1, sup_left_comm,
    ← sup_assoc]

theorem zmod_lem_78 (hi : i ≤ m + 1) (h : q * (p : ZMod (p ^ (m + 1))) ^ i = 0) :
    (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) ∣ q := by
  have : p ^ (m + 1 - i) * p ^ i ∣ q.val * p ^ i := by
    rw [pow_sub_mul_pow p hi]
    exact (ZMod.natCast_eq_zero_iff _ _).1 (by push_cast [ZMod.natCast_zmod_val]; exact h)
  obtain ⟨t, ht⟩ := Nat.dvd_of_mul_dvd_mul_right (pow_pos (Fact.out : p.Prime).pos i) this
  exact ⟨t, by rw [← ZMod.natCast_zmod_val q, ht]; push_cast; rfl⟩

theorem zmod_lem_82 (h : AuxNs391 a b c d) (hi : i ≤ m) :
    aux_sym_192 (aux_sym_3702 ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (aux_sym_4184 0 c d s) ⊓ aux_sym_68 1 c d =
      aux_sym_68 ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) c d := by
  have hP : (p : ZMod (p ^ (m + 1))) ^ (m + 1) = 0 := by
    exact_mod_cast ZMod.natCast_self (p ^ (m + 1))
  have hQP : (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * (p : ZMod (p ^ (m + 1))) ^ i = 0 := by
    rw [pow_sub_mul_pow _ (by omega), hP]
  have hQ : (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) = (p : ZMod (p ^ (m + 1))) ^ (m - i) * p := by
    rw [← pow_succ]; congr 1; omega
  have h2 : (p : ZMod (p ^ (m + 1))) ^ (m - i) * (p : ZMod (p ^ (m + 1))) ^ (i + 1) = 0 := by
    rw [← pow_add, show m - i + (i + 1) = m + 1 by omega, hP]
  rw [zmod_lem_161 h]
  refine le_antisymm ?_ (le_inf (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2
    (zmod_iff_lem_19.2 ⟨p ^ (m + 1 - i), -(s * p ^ (m - i)), by
      linear_combination (norm := module) hQP • (aux_sym_253 a + s • aux_sym_253 b) - h2 • (s • aux_sym_253 b) +
        hQ • (s • aux_sym_253 d)⟩))
    ((Submodule.span_singleton_le_iff_mem _ _).2 (zmod_iff_lem_19.2 ⟨0, p ^ (m - i), by
      linear_combination (norm := module) h2 • aux_sym_253 b - hQ • aux_sym_253 d⟩))) aux_le_lem_10159)
  rintro w ⟨hw, hw'⟩
  obtain ⟨x, y, rfl⟩ := zmod_iff_lem_19.1 hw
  have ha := congrArg (· a) ((aux_iff_lem_543 h.cd).1 hw')
  have hb := congrArg (· b) ((aux_iff_lem_543 h.cd).1 hw')
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, h.aux_sym_82, ne_eq,
    not_false_eq_true] at ha hb
  obtain ⟨x', rfl⟩ := zmod_lem_78 (by omega) ha.symm
  obtain ⟨z, hz⟩ := zmod_lem_78 (i := i)
    (q := (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * x' * s + y * (p : ZMod (p ^ (m + 1))))
    (by omega) (by linear_combination -hb)
  exact zmod_iff_lem_19.2 ⟨x', z, by linear_combination (norm := module) -(hz • aux_sym_253 d) -
    hz • ((p : ZMod (p ^ (m + 1))) ^ i • aux_sym_253 b) - hQP • (z • aux_sym_253 b + x' • aux_sym_253 a)⟩

theorem aux_eq_lem_11253 (h : AuxNs391 a b c d) : (aux_sym_4184 i a b s ⊔ aux_sym_68 q c d) ⊓ aux_sym_68 1 c d = aux_sym_68 q c d := by
  rw [sup_comm, sup_inf_assoc_of_le _ aux_le_lem_10159, disjoint_iff.1
    ((aux_lem_8484 h.cd).disjoint.symm.mono_left
      (le_inf (aux_le_lem_3628 h.ac.symm h.aux_sym_10091.symm) (aux_le_lem_3628 h.ad.symm h.aux_sym_2926.symm))), sup_bot_eq]

end aux_sym_4249.AuxNs4096.AuxNs2871
