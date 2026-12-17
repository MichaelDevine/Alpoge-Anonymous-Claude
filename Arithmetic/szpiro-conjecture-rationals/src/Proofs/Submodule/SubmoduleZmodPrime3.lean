module
public import Proofs.Measure.MeasureSubmoduleZmod
public import Proofs.Matrix.MatrixFinrankSubmodule3

@[expose] public section
open Filter
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs6279
open aux_sym_1256
variable {p m d : ℕ}

theorem aux_lem_19392 {L : Type} [PartialOrder L] {a b : L} (fin : (Set.Icc a b).Finite) (le : a ≤ b) :
    Relation.ReflTransGen (· ⋖ ·) a b := by
  classical
  have := fin.fintype
  have := Fintype.toLocallyFiniteOrder (α := Set.Icc a b)
  have chain := le_iff_reflTransGen_covBy.1 (show (⟨a, le_rfl, le⟩ : Set.Icc a b) ≤ ⟨b, le, le_rfl⟩ from le)
  exact chain.lift Subtype.val fun _ _ h =>
    h.image (OrderEmbedding.subtype _) (Subtype.range_coe.symm ▸ Set.ordConnected_Icc)

def gen (g : aux_sym_2902 p m) (j : Fin d → ℕ) (l : Fin d) : aux_sym_7019 p m := (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j l) • aux_sym_53 g l

theorem aux_lem_27281 (g : aux_sym_2902 p m) (j : Fin d → ℕ) (l : Fin d) : gen g j l ∈ aux_decl_431 g j :=
  Submodule.mem_iSup_of_mem l (Submodule.mem_span_singleton_self _)

theorem aux_lem_17924 {g : aux_sym_2902 p m} {j : Fin d → ℕ} {N : aux_sym_10453 p m} : aux_decl_431 g j ≤ N ↔ ∀ l, gen g j l ∈ N :=
  iSup_le_iff.trans (forall_congr' fun _ => Submodule.span_singleton_le_iff_mem _ _)

theorem zmod_eq_zero_lem_4 : (p : ZMod (p ^ (m + 1))) ^ (m + 1) = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

theorem aux_lem_23983 (l₀ : Fin d) (c : Fin d → ZMod (p ^ (m + 1))) (h₀ : c l₀ = 0) :
    ∃ h : aux_sym_2902 p m, AuxNs4788.AuxStruct101 h d ∧ ∀ l : Fin d, aux_sym_53 h l = aux_sym_253 l - c l • aux_sym_253 l₀ := by
  let ψ : Module.Dual (ZMod (p ^ (m + 1))) (aux_sym_7019 p m) := -∑ l : Fin d, c l • Finsupp.lapply (l : ℕ)
  have aux_sym_3679 : ∀ l : Fin d, ψ (aux_sym_253 l) = -c l := fun l => by
    simp [ψ, Finsupp.single_apply, Fin.val_inj]
  have aux_sym_3399 : ∀ l, d ≤ l → ψ (aux_sym_253 l) = 0 := fun l hl => by
    have ne : ∀ k : Fin d, l ≠ k := fun k => (k.2.trans_le hl).ne'
    simp [ψ, ne]
  have unit : IsUnit (1 + ψ (aux_sym_253 l₀)) := by simp [aux_sym_3679, h₀]
  refine ⟨aux_sym_7945.auxDef_4147 ψ (aux_sym_253 l₀) unit (eventually_atTop.2 ⟨d, aux_sym_3399⟩),
    aux_sym_7945.of_finset_lem_100 _ _ aux_sym_3399 (aux_sym_7945.mem_of_finset_lem_27 (Finset.mem_range.2 l₀.2)), fun l => ?_⟩
  rw [aux_sym_53, aux_sym_7945.aux_eq_lem_9168, aux_sym_3679, neg_smul, sub_eq_add_neg]

theorem eq_of_zmod_lem_224 (g : aux_sym_2902 p m) {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) (l₀ : Fin d)
    (χ : Fin d → ZMod (p ^ (m + 1))) (h₀ : χ l₀ = 0) (hχ : ∀ l, χ l = 0 ∨ j l₀ ≤ j l) :
    ∃ h : aux_sym_2902 p m, AuxNs4788.AuxStruct101 h d ∧ ∀ l, gen (g * h) j l = gen g j l - χ l • gen g j l₀ := by
  obtain ⟨h, aux_sym_7472, hfr⟩ := aux_lem_23983 l₀ (fun l => χ l * (p : ZMod (p ^ (m + 1))) ^ (j l - j l₀)) (by simp [h₀])
  have aux_sym_864 : ∀ l : Fin d, aux_sym_53 (g * h) l = aux_sym_53 g l - (χ l * (p : ZMod (p ^ (m + 1))) ^ (j l - j l₀)) • aux_sym_53 g l₀ :=
    fun l => by rw [show aux_sym_53 (g * h) l = g.1 (aux_sym_53 h l) from rfl, hfr, map_sub, map_smul]
  refine ⟨h, aux_sym_7472, fun l => ?_⟩
  rw [gen, aux_sym_864, smul_sub, gen, gen, smul_smul, smul_smul]
  rcases hχ l with zero | le
  · simp [zero]
  · have := hj l
    rw [mul_left_comm, ← pow_add, show m + 1 - j l + (j l - j l₀) = m + 1 - j l₀ by omega]

variable [Fact p.Prime]

theorem aux_sym_8981 (c : ZMod (p ^ (m + 1))) : IsUnit c ∨ (p : ZMod (p ^ (m + 1))) ∣ c := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective c
  by_cases h : p ∣ n
  · exact .inr (Nat.cast_dvd_cast h)
  · exact .inl ((ZMod.isUnit_iff_coprime _ _).2
      (((Fact.out : p.Prime).coprime_iff_not_dvd.2 h).symm.pow_right _))

section Cover
variable {N₁ N : aux_sym_10453 p m} {v : aux_sym_7019 p m}
omit [Fact p.Prime]

theorem aux_lem_6054 (aux_sym_5928 : N₁ ⋖ N) (aux_sym_6589 : v ∈ N) (hv₁ : v ∉ N₁) {x : aux_sym_7019 p m} (hx : x ∈ N) :
    ∃ c : ZMod (p ^ (m + 1)), x - c • v ∈ N₁ := by
  have lt : N₁ < N₁ ⊔ .span _ {v} := left_lt_sup.2 fun h => hv₁ (h (Submodule.mem_span_singleton_self v))
  have eq := (aux_sym_5928.eq_or_eq lt.le (sup_le aux_sym_5928.le ((Submodule.span_singleton_le_iff_mem _ _).2 aux_sym_6589))).resolve_left lt.ne'
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (eq.ge hx)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  exact ⟨c, by simpa using hy⟩

theorem zmod_mem_lem_3 (aux_sym_5928 : N₁ ⋖ N) (aux_sym_6589 : v ∈ N) : (p : ZMod (p ^ (m + 1))) • v ∈ N₁ := by
  by_contra hp
  obtain ⟨c, hc⟩ := aux_lem_6054 aux_sym_5928 (N.smul_mem _ aux_sym_6589) hp aux_sym_6589
  have nil : IsNilpotent (c * (p : ZMod (p ^ (m + 1)))) :=
    ⟨m + 1, by rw [mul_pow, zmod_eq_zero_lem_4, mul_zero]⟩
  rw [smul_smul, ← one_smul (ZMod (p ^ (m + 1))) v, smul_smul, mul_one, ← sub_smul,
    N₁.smul_mem_iff_of_isUnit nil.isUnit_one_sub] at hc
  exact hp (N₁.smul_mem _ hc)
end Cover

theorem aux_lt_lem_1272 {g : aux_sym_2902 p m} {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) {N₁ : aux_sym_10453 p m} (aux_sym_5928 : N₁ ⋖ aux_decl_431 g j)
    {l₀ : Fin d} (h₀ : gen g j l₀ ∉ N₁) (h : ∀ l, l ≠ l₀ → gen g j l ∈ N₁) :
    0 < j l₀ ∧ N₁ = aux_decl_431 g (Function.update j l₀ (j l₀ - 1)) := by
  have pos : 0 < j l₀ := Nat.pos_of_ne_zero fun e => h₀ (by simp [gen, e, zmod_eq_zero_lem_4])
  set j' := Function.update j l₀ (j l₀ - 1)
  have aux_sym_1626 : ∀ l, l ≠ l₀ → gen g j' l = gen g j l := fun l hl => by simp [gen, j', hl]
  have lower : gen g j' l₀ = (p : ZMod (p ^ (m + 1))) • gen g j l₀ := by
    have := hj l₀
    rw [gen, gen, smul_smul, ← pow_succ', show j' l₀ = j l₀ - 1 by simp [j'],
      show m + 1 - (j l₀ - 1) = m + 1 - j l₀ + 1 by omega]
  have le : aux_decl_431 g j' ≤ N₁ := aux_lem_17924.2 fun l => by
    rcases eq_or_ne l l₀ with rfl | hl
    · exact lower ▸ zmod_mem_lem_3 aux_sym_5928 (aux_lem_27281 g j l)
    · exact (aux_sym_1626 l hl).symm ▸ h l hl
  have span : aux_decl_431 g j ≤ aux_decl_431 g j' ⊔ .span _ {gen g j l₀} := aux_lem_17924.2 fun l => by
    rcases eq_or_ne l l₀ with rfl | hl
    · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    · exact Submodule.mem_sup_left (aux_sym_1626 l hl ▸ aux_lem_27281 g j' l)
  refine ⟨pos, le_antisymm (fun x hx => ?_) le⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (span (aux_sym_5928.le hx))
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rcases aux_sym_8981 c with unit | ⟨c, rfl⟩
  · exact absurd ((N₁.smul_mem_iff_of_isUnit unit).1 ((N₁.add_mem_iff_right (le hy)).1 hx)) h₀
  · rw [mul_comm, mul_smul, ← lower]
    exact add_mem hy (Submodule.smul_mem _ _ (aux_lem_27281 g j' l₀))

theorem aux_lt_lem_34 {g : aux_sym_2902 p m} {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) {N₁ : aux_sym_10453 p m} (aux_sym_5928 : N₁ ⋖ aux_decl_431 g j) :
    ∃ (h : aux_sym_2902 p m) (l₀ : Fin d), AuxNs4788.AuxStruct101 h d ∧ 0 < j l₀ ∧ aux_decl_431 g j = aux_decl_431 (g * h) j ∧
      N₁ = aux_decl_431 (g * h) (Function.update j l₀ (j l₀ - 1)) := by
  classical
  have some : (Finset.univ.filter fun l => gen g j l ∉ N₁).Nonempty := by
    obtain ⟨l, hl⟩ := not_forall.1 (mt aux_lem_17924.2 aux_sym_5928.lt.not_ge)
    exact ⟨l, by simpa using hl⟩
  obtain ⟨l₀, h₀, least⟩ := Finset.exists_min_image _ j some
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₀ least
  have choice : ∀ l, ∃ c : ZMod (p ^ (m + 1)), (l = l₀ → c = 0) ∧ (c = 0 ∨ j l₀ ≤ j l) ∧
      (l ≠ l₀ → gen g j l - c • gen g j l₀ ∈ N₁) := fun l => by
    by_cases hl : l = l₀ ∨ gen g j l ∈ N₁
    · exact ⟨0, fun _ => rfl, .inl rfl, fun ne => by simpa using hl.resolve_left ne⟩
    · obtain ⟨c, hc⟩ := aux_lem_6054 aux_sym_5928 (aux_lem_27281 g j l₀) h₀ (aux_lem_27281 g j l)
      exact ⟨c, fun e => (hl (.inl e)).elim, .inr (least l fun e => hl (.inr e)), fun _ => hc⟩
  choose χ χ₀ h_step_22621 h_step_1629 using choice
  obtain ⟨h, aux_sym_7472, hgen⟩ := eq_of_zmod_lem_224 g hj l₀ χ (χ₀ l₀ rfl) h_step_22621
  have fixed : gen (g * h) j l₀ = gen g j l₀ := by simp [hgen, χ₀ l₀ rfl]
  have aux_sym_1626 : aux_decl_431 g j = aux_decl_431 (g * h) j := le_antisymm
    (aux_lem_17924.2 fun l => by
      rw [← sub_add_cancel (gen g j l) (χ l • gen g j l₀), ← hgen, ← fixed]
      exact add_mem (aux_lem_27281 _ j l) (Submodule.smul_mem _ _ (aux_lem_27281 _ j l₀)))
    (aux_lem_17924.2 fun l => hgen l ▸ sub_mem (aux_lem_27281 g j l) (Submodule.smul_mem _ _ (aux_lem_27281 g j l₀)))
  obtain ⟨pos, eq⟩ := aux_lt_lem_1272 hj (aux_sym_1626 ▸ aux_sym_5928) (fixed ▸ h₀) fun l hl => hgen l ▸ h_step_1629 l hl
  exact ⟨h, l₀, aux_sym_7472, pos, aux_sym_1626, eq⟩

end aux_sym_4249.AuxNs4096.AuxNs6279
