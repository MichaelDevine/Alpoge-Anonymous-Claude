module
public import Proofs.Measure.MeasureSubmoduleZmod
public import Proofs.Matrix.MatrixFinrankSubmodule15

@[expose] public section
open Filter
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs6279
open aux_sym_1256
variable {p m d : ℕ}

theorem aux_lem_19392 {L : Type} [PartialOrder L] {a b : L} (fin : (Set.Icc a b).Finite)
    (le : a ≤ b) : Relation.ReflTransGen (· ⋖ ·) a b := by
  classical
  have := fin.fintype
  let := Fintype.toLocallyFiniteOrder (α := Set.Icc a b)
  refine ((le_iff_reflTransGen_covBy (x := (⟨a, le_rfl, le⟩ : Set.Icc a b))
    (y := ⟨b, le, le_rfl⟩)).1 le).lift Subtype.val fun x y h => ⟨h.1, fun c hx hy => ?_⟩
  exact h.2 (c := ⟨c, x.2.1.trans hx.le, hy.le.trans y.2.2⟩) hx hy
def gen (g : aux_sym_2902 p m) (j : Fin d → ℕ) (l : Fin d) : aux_sym_7019 p m :=
  (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j l) • aux_sym_53 g l
theorem aux_lem_27281 (g : aux_sym_2902 p m) (j : Fin d → ℕ) (l : Fin d) : gen g j l ∈ aux_decl_431 g j :=
  le_iSup (fun l : Fin d => aux_decl_292 (aux_sym_53 g l) (j l)) l (Submodule.mem_span_singleton_self _)
theorem aux_lem_17924 {g : aux_sym_2902 p m} {j : Fin d → ℕ} {N : aux_sym_10453 p m} : aux_decl_431 g j ≤ N ↔ ∀ l, gen g j l ∈ N := by
  simp only [aux_decl_431, aux_decl_292, iSup_le_iff, Submodule.span_singleton_le_iff_mem]; rfl
theorem zmod_eq_zero_lem_4 : (p : ZMod (p ^ (m + 1))) ^ (m + 1) = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]
theorem aux_lem_23983 (l₀ : Fin d) (c : Fin d → ZMod (p ^ (m + 1))) (h₀ : c l₀ = 0) :
    ∃ h : aux_sym_2902 p m, AuxNs4788.AuxStruct101 h d ∧ ∀ l : Fin d, aux_sym_53 h l = aux_sym_253 l - c l • aux_sym_253 l₀ := by
  classical
  let ψ : Module.Dual _ (aux_sym_7019 p m) := -∑ k : Fin d, c k • Finsupp.lapply (k : ℕ)
  have aux_sym_3399 : ∀ l : ℕ, d ≤ l → ψ (aux_sym_253 l) = 0 := fun l hl => by
    simp only [ψ, LinearMap.neg_apply, neg_eq_zero, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun (k : Fin d) _ => by simp [(k.2.trans_le hl).ne']
  have aux_sym_3679 : ∀ l : Fin d, ψ (aux_sym_253 l) = -c l := fun l => by
    simp [ψ, Finsupp.single_apply, Fin.val_inj]
  refine ⟨aux_sym_7945.auxDef_4147 ψ (aux_sym_253 l₀) (by rw [aux_sym_3679, h₀, neg_zero, add_zero]; exact isUnit_one)
    (eventually_atTop.2 ⟨d, aux_sym_3399⟩), aux_sym_7945.of_finset_lem_100 _ _ aux_sym_3399
    (aux_sym_7945.mem_of_finset_lem_27 (Finset.mem_range.2 l₀.2)), fun l => ?_⟩
  rw [aux_sym_53, aux_sym_7945.aux_eq_lem_9168, aux_sym_3679, neg_smul, ← sub_eq_add_neg]
theorem eq_of_zmod_lem_224 (g : aux_sym_2902 p m) {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) (l₀ : Fin d)
    (χ : Fin d → ZMod (p ^ (m + 1))) (h₀ : χ l₀ = 0) (hχ : ∀ l, χ l = 0 ∨ j l₀ ≤ j l) :
    ∃ h : aux_sym_2902 p m, AuxNs4788.AuxStruct101 h d ∧ ∀ l, gen (g * h) j l = gen g j l - χ l • gen g j l₀ := by
  classical
  obtain ⟨h, aux_sym_7472, hh⟩ := aux_lem_23983 l₀
    (fun l => if j l₀ ≤ j l then χ l * (p : ZMod (p ^ (m + 1))) ^ (j l - j l₀) else 0)
    (by simp [h₀])
  refine ⟨h, aux_sym_7472, fun l => ?_⟩
  change _ • g.1 (aux_sym_53 h l) = _
  rw [hh, map_sub, map_smul, smul_sub, smul_smul, gen, gen, smul_smul]
  split_ifs with hl
  · rw [mul_left_comm, ← pow_add, tsub_add_tsub_cancel (hj l) hl]
  · simp [(hχ l).resolve_right hl]

variable [Fact p.Prime]

theorem aux_sym_8981 (c : ZMod (p ^ (m + 1))) : IsUnit c ∨ (p : ZMod (p ^ (m + 1))) ∣ c := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val c]
  by_cases h : p ∣ c.val
  · exact Or.inr (Nat.cast_dvd_cast h)
  · exact Or.inl ((ZMod.isUnit_iff_coprime _ _).2
      (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).2 h).symm))

section Cover
variable {N₁ N : aux_sym_10453 p m} {v : aux_sym_7019 p m}
omit [Fact p.Prime]

theorem aux_lem_6054 (aux_sym_5928 : N₁ ⋖ N) (aux_sym_6589 : v ∈ N) (hv₁ : v ∉ N₁) {x : aux_sym_7019 p m} (hx : x ∈ N) :
    ∃ c : ZMod (p ^ (m + 1)), x - c • v ∈ N₁ := by
  have top : N₁ ⊔ Submodule.span _ {v} = N :=
    (aux_sym_5928.wcovBy.eq_or_eq le_sup_left
      (sup_le aux_sym_5928.le ((Submodule.span_singleton_le_iff_mem _ _).2 aux_sym_6589))).resolve_left
      fun e => hv₁ (e.le (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)))
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (top.ge hx)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  exact ⟨c, by rwa [add_sub_cancel_right]⟩
theorem zmod_mem_lem_3 (aux_sym_5928 : N₁ ⋖ N) (aux_sym_6589 : v ∈ N) : (p : ZMod (p ^ (m + 1))) • v ∈ N₁ := by
  by_contra h
  obtain ⟨c, hc⟩ := aux_lem_6054 aux_sym_5928 (N.smul_mem _ aux_sym_6589) h aux_sym_6589
  have hu : IsUnit (1 - c * p) :=
    IsNilpotent.isUnit_one_sub ⟨m + 1, by rw [mul_pow, zmod_eq_zero_lem_4, mul_zero]⟩
  rw [smul_smul, ← one_smul (ZMod (p ^ (m + 1))) v, smul_smul, mul_one, ← sub_smul] at hc
  exact h (N₁.smul_mem _ ((N₁.smul_mem_iff' hu.unit).1 hc))

end Cover
theorem aux_lt_lem_1272 {g : aux_sym_2902 p m} {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) {N₁ : aux_sym_10453 p m}
    (aux_sym_5928 : N₁ ⋖ aux_decl_431 g j) {l₀ : Fin d} (h₀ : gen g j l₀ ∉ N₁) (h : ∀ l, l ≠ l₀ → gen g j l ∈ N₁) :
    0 < j l₀ ∧ N₁ = aux_decl_431 g (Function.update j l₀ (j l₀ - 1)) := by
  classical
  have pos : 0 < j l₀ := Nat.pos_of_ne_zero fun e => h₀ (by
    rw [gen, e, Nat.sub_zero, zmod_eq_zero_lem_4, zero_smul]; exact N₁.zero_mem)
  have hg : ∀ l, gen g (Function.update j l₀ (j l₀ - 1)) l =
      if l = l₀ then (p : ZMod (p ^ (m + 1))) • gen g j l₀ else gen g j l := fun l => by
    split_ifs with hl
    · subst hl
      rw [gen, gen, Function.update_self, smul_smul, ← pow_succ',
        show m + 1 - (j l - 1) = m + 1 - j l + 1 by have := hj l; omega]
    · rw [gen, gen, Function.update_of_ne hl]
  have low : aux_decl_431 g (Function.update j l₀ (j l₀ - 1)) ≤ N₁ := aux_lem_17924.2 fun l => by
    rw [hg]
    split_ifs with hl
    exacts [zmod_mem_lem_3 aux_sym_5928 (aux_lem_27281 g j l₀), h l hl]
  refine ⟨pos, le_antisymm (fun x hx => ?_) low⟩
  have up : aux_decl_431 g j ≤ aux_decl_431 g (Function.update j l₀ (j l₀ - 1)) ⊔ Submodule.span _ {gen g j l₀} :=
    aux_lem_17924.2 fun l => by
      by_cases hl : l = l₀
      · exact hl ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      · exact Submodule.mem_sup_left
          (by simpa [hg, hl] using aux_lem_27281 g (Function.update j l₀ (j l₀ - 1)) l)
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (up (aux_sym_5928.le hx))
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  refine add_mem hy ?_
  rcases aux_sym_8981 c with hc | ⟨k, rfl⟩
  · exact (h₀ ((N₁.smul_mem_iff' hc.unit).1 (by simpa using N₁.sub_mem hx (low hy)))).elim
  · rw [mul_comm, ← smul_smul]
    exact Submodule.smul_mem _ k
      (by simpa [hg] using aux_lem_27281 g (Function.update j l₀ (j l₀ - 1)) l₀)
theorem aux_lt_lem_34 {g : aux_sym_2902 p m} {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) {N₁ : aux_sym_10453 p m}
    (aux_sym_5928 : N₁ ⋖ aux_decl_431 g j) :
    ∃ (h : aux_sym_2902 p m) (l₀ : Fin d), AuxNs4788.AuxStruct101 h d ∧ 0 < j l₀ ∧ aux_decl_431 g j = aux_decl_431 (g * h) j ∧
      N₁ = aux_decl_431 (g * h) (Function.update j l₀ (j l₀ - 1)) := by
  classical
  have hS : ∃ l, gen g j l ∉ N₁ := by
    by_contra hc
    exact lt_irrefl _ (aux_sym_5928.lt.trans_le (aux_lem_17924.2 fun l => not_not.1 fun h => hc ⟨l, h⟩))
  obtain ⟨l₀, hl₀, aux_sym_2099⟩ := (Finset.univ.filter fun l => gen g j l ∉ N₁).exists_min_image j
    (let ⟨l, hl⟩ := hS; ⟨l, by simpa using hl⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl₀ aux_sym_2099
  choose c hc using fun l => aux_lem_6054 aux_sym_5928 (aux_lem_27281 g j l₀) hl₀ (aux_lem_27281 g j l)
  obtain ⟨h, aux_sym_7472, hh⟩ := eq_of_zmod_lem_224 g hj l₀
    (fun l => if l = l₀ ∨ gen g j l ∈ N₁ then 0 else c l) (by simp) fun l => by
      split_ifs with hl
      exacts [Or.inl rfl, Or.inr (aux_sym_2099 l (not_or.1 hl).2)]
  have e0 : gen (g * h) j l₀ = gen g j l₀ := by simp [hh]
  have heq : aux_decl_431 g j = aux_decl_431 (g * h) j := by
    refine le_antisymm (aux_lem_17924.2 fun l => ?_) (aux_lem_17924.2 fun l => ?_)
    · rw [← sub_add_cancel (gen g j l) ((if l = l₀ ∨ gen g j l ∈ N₁ then 0 else c l) • gen g j l₀),
        ← hh, ← e0]
      exact add_mem (aux_lem_27281 _ _ _) (Submodule.smul_mem _ _ (aux_lem_27281 _ _ _))
    · rw [hh]
      exact sub_mem (aux_lem_27281 _ _ _) (Submodule.smul_mem _ _ (aux_lem_27281 _ _ _))
  obtain ⟨pos, hN⟩ := aux_lt_lem_1272 hj (heq ▸ aux_sym_5928) (by rwa [e0]) fun l hl => by
    rw [hh]
    split_ifs with h'
    exacts [by simpa using h'.resolve_left hl, hc l]
  exact ⟨h, l₀, aux_sym_7472, pos, heq, hN⟩

end aux_sym_4249.AuxNs4096.AuxNs6279
