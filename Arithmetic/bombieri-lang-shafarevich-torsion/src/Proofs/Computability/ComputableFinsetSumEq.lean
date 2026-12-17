import Proofs.MvPolynomial.MvpolyComplexComputableDefs

set_option autoImplicit false
namespace aux_sym_4970.AuxNs5714
open aux_sym_4970.AuxStruct245 aux_sym_4970.AuxStruct245.aux_decl_845 Classical

theorem aux_eq_lem_8831 (n : ℕ) : cd (n : ℤ) = 2 * n := congrFun Equiv.natSumNatEquivNat_apply (.inl n)
theorem aux_eq_lem_6659 (n : ℕ) : cd (Int.negSucc n) = 2 * n + 1 := congrFun Equiv.natSumNatEquivNat_apply (.inr n)
theorem aux_lem_17837 (z : ℤ) : z.natAbs = (cd z + 1) / 2 := by
  rcases z with n | n
  · rw [Int.ofNat_eq_natCast, aux_eq_lem_8831, Int.natAbs_natCast]
    omega
  · rw [aux_eq_lem_6659, Int.natAbs_negSucc]
    omega
theorem finset_sum_eq_lem_155 (f : ℕ → ℕ) (n : ℕ) : (n.rec 0 fun j s => s + f j : ℕ) = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]
variable {Γ : AuxStruct232} {ι : Γ.α → Type} [∀ a, aux_decl_845 (ι a)]
theorem aux_lem_32816 {z : Γ.α → ℤ} (h : AuxStruct54 Γ z) : aux_sym_4937 Γ fun a => (z a).natAbs :=
  let ⟨g, hg, e⟩ := h; ⟨fun k => (g k + 1) / 2, Primrec.nat_div.comp (Primrec.succ.comp hg) (Primrec.const 2), fun a => (aux_lem_17837 _).trans (congrArg (fun x => (x + 1) / 2) (e a))⟩
theorem of_computable_lem_11 {u v : Γ.α → ℕ} (h : aux_sym_4937 Γ u) (h' : aux_sym_4937 Γ v) (f : ℕ → ℕ → ℕ) (hf : Primrec₂ f) : aux_sym_4937 Γ fun a => f (u a) (v a) :=
  let ⟨_, hg, e⟩ := h; let ⟨_, hg', e'⟩ := h'; ⟨_, hf.comp hg hg', fun a => congrArg₂ f (e a) (e' a)⟩
theorem aux_lem_13003 {u v : Γ.α → ℕ} (h : aux_sym_4937 Γ u) (h' : aux_sym_4937 Γ v) (p : ℕ → ℕ → Prop) (hp : PrimrecRel p) : aux_sym_7730 Γ fun a => p (u a) (v a) :=
  let ⟨_, hg, e⟩ := h; let ⟨_, hg', e'⟩ := h'; ⟨_, hp.comp hg hg', fun a => iff_of_eq (congrArg₂ p (e a) (e' a))⟩
theorem aux_lem_4826 (T : aux_sym_6522 Γ ι) (p : ∀ a, ι a → Prop) (h : aux_sym_7730 (Γ.aux_sym_9982 ι) fun z => p z.1 z.2) : aux_sym_7730 Γ fun a => ∀ i, p a i := by
  obtain ⟨b, m, hb, hm, H⟩ := T
  obtain ⟨q, hq, e⟩ := h
  refine ⟨fun k => ∀ n < b k, ¬ (m k n ∧ ¬ q (k.pair n)), (PrimrecRel.forall_lt (R := fun n k => ¬ (m k n ∧ ¬ q (k.pair n)))
    ((hm.comp Primrec.snd Primrec.fst).and (hq.comp (Primrec₂.natPair.comp Primrec.snd Primrec.fst)).not).not).comp hb Primrec.id, fun a => ?_⟩
  simp only [(H a).2]
  exact ⟨fun h n _ ⟨⟨i, z⟩, r⟩ => r (z ▸ (e ⟨a, i⟩).1 (h i)), fun h i => (e ⟨a, i⟩).2 (not_not.1 fun r => h _ ((H a).1 i) ⟨⟨i, rfl⟩, r⟩)⟩
theorem sum_lem_203 [∀ a, Fintype (ι a)] (T : aux_sym_6522 Γ ι) (g : ∀ a, ι a → ℕ) (h : aux_sym_4937 (Γ.aux_sym_9982 ι) fun z => g z.1 z.2) : aux_sym_4937 Γ fun a => ∑ i, g a i := by
  obtain ⟨b, m, hb, hm, H⟩ := T
  obtain ⟨G, hG, e⟩ := h
  have s : Primrec fun p : ℕ × ℕ × ℕ => p.2.1 := Primrec.fst.comp Primrec.snd
  refine ⟨_, Primrec.nat_rec' (h := fun k p => p.2 + if m k p.1 then G (k.pair p.1) else 0) hb (Primrec.const 0) (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
    (Primrec.ite (hm.comp Primrec.fst s) (hG.comp (Primrec₂.natPair.comp Primrec.fst s)) (Primrec.const 0))), fun a => ?_⟩
  refine Eq.trans ?_ (finset_sum_eq_lem_155 (fun n => if m (Γ.enc a) n then G ((Γ.enc a).pair n) else 0) _).symm
  have f : (Finset.range (b (Γ.enc a))).filter (m (Γ.enc a)) = Finset.univ.image (cd : ι a → ℕ) := Finset.ext fun n => by
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and, (H a).2]
    exact ⟨And.right, fun ⟨i, z⟩ => ⟨z ▸ (H a).1 i, i, z⟩⟩
  rw [← Finset.sum_filter, f, Finset.sum_image fun _ _ _ _ h => inj h]
  exact Finset.sum_congr rfl fun i _ => e ⟨a, i⟩

theorem aux_sym_373 : aux_sym_4970.AuxStruct245.AuxNs1720 := by
  refine ⟨fun Γ u v h h' => ⟨of_computable_lem_11 h h', of_computable_lem_11 h h' (· ^ ·) (Primrec₂.unpaired'.1 Nat.Primrec.pow), ?_, aux_lem_13003 h h'⟩, fun _ _ => aux_lem_32816,
    fun Γ p q ⟨r, hr, e⟩ => ⟨⟨_, hr.not, fun a => not_congr (e a)⟩, fun ⟨r', hr', e'⟩ => ⟨_, hr.and hr', fun a => and_congr (e a) (e' a)⟩, ?_⟩,
    fun _ => ⟨id, Primrec.id, fun _ => rfl⟩, fun _ _ _ _ T => ⟨sum_lem_203 T, aux_lem_4826 T⟩⟩
  · obtain ⟨g, hg, e⟩ := h
    exact ⟨_, Primrec.nat_mul.comp (Primrec.const 2) hg, fun a => (aux_eq_lem_8831 _).trans (congrArg (2 * ·) (e a))⟩
  · intro _
    exact ⟨fun k => if r k then 1 else 0, Primrec.ite hr (Primrec.const 1) (Primrec.const 0), fun a => if_congr (e a) rfl rfl⟩
end aux_sym_4970.AuxNs5714
