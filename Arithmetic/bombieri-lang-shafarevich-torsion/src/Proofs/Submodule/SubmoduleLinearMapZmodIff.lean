module

public import Proofs.Measure.MeasureSubmoduleLinearMap8
public import Proofs.Submodule.SubmoduleLinearMapZmod
public import Proofs.Matrix.MatrixFinrankSubmodule3

@[expose] public section

open Filter
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_4249.aux_sym_1256
variable {p m : ℕ} {k k' : ℕ →₀ ℤ} {g : aux_sym_2902 p m}

theorem aux_iff_lem_519 {c : ℤ} {v : aux_sym_7019 p m} : v ∈ finsuppDef_46 p m k c ↔ ∀ l, k l ≠ c → v l = 0 := Finsupp.mem_supported' _ _

theorem aux_iff_lem_1137 {N : aux_sym_10453 p m} {v : aux_sym_7019 p m} : v ∈ aux_sym_192 g N ↔ g.1.symm v ∈ N := Submodule.mem_map_equiv _

theorem aux_eq_lem_7756 {N N' : aux_sym_10453 p m} (h : ∀ v, g.1 v ∈ N' ↔ v ∈ N) : aux_sym_192 g N = N' :=
  Submodule.ext fun v => by rw [aux_iff_lem_1137, ← h, LinearEquiv.apply_symm_apply]

theorem aux_eq_lem_11027 (g : aux_sym_2902 p m) (v : aux_sym_7019 p m) : aux_sym_192 g (aux_sym_251 v) = aux_sym_251 (g.1 v) := by
  rw [aux_sym_192, Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe]

theorem aux_lem_32901 (l : ℕ) : aux_sym_1256.aux_sym_53 (1 : aux_sym_2902 p m) l = aux_sym_253 l := rfl
theorem aux_sym_2902.aux_eq_lem_179 (g g' : aux_sym_2902 p m) (v : aux_sym_7019 p m) : (g * g').1 v = g.1 (g'.1 v) := rfl

theorem AuxNs1569.mul {g' : aux_sym_2902 p m} {k'' : ℕ →₀ ℤ} (h : AuxNs1569 g k' k'') (h' : AuxNs1569 g' k k') : AuxNs1569 (g * g') k k'' :=
  fun c => by rw [← h c, ← h' c, aux_sym_192, aux_sym_192, aux_sym_192, ← Submodule.map_comp]; rfl
theorem aux_lem_14350 {N : aux_sym_10453 p m} {c : ℤ} (h : N ≤ finsuppDef_46 p m k c) : AuxNs5223 k N :=
  le_antisymm (le_iSup_of_le c (le_inf le_rfl h)) (iSup_le fun _ => inf_le_left)

theorem aux_eq_lem_10008 (a : ℕ) (u : aux_sym_7019 p m) : (aux_sym_6009 a u).1 (aux_sym_253 a) = aux_sym_253 a + u.erase a := by
  rw [aux_eq_lem_14912, Finsupp.single_eq_same, one_smul]
theorem aux_eq_lem_13499 {a : ℕ} (u : aux_sym_7019 p m) {v : aux_sym_7019 p m} (h : v a = 0) : (aux_sym_6009 a u).1 v = v := by
  rw [aux_eq_lem_14912, h, zero_smul, add_zero]
theorem aux_eq_lem_6405 {a l : ℕ} (u : aux_sym_7019 p m) (h : l ≠ a) : (aux_sym_6009 a u).1 (aux_sym_253 l) = aux_sym_253 l :=
  aux_eq_lem_13499 u (Finsupp.single_eq_of_ne h.symm)
theorem aux_eq_lem_7842 (a : ℕ) (u v : aux_sym_7019 p m) : (aux_sym_6009 a u).1 v a = v a := by simp [aux_eq_lem_14912]
theorem aux_lem_25150 {a : ℕ} {u : aux_sym_7019 p m} (h : u.erase a ∈ finsuppDef_46 p m k (k a)) : AuxNs1569 (aux_sym_6009 a u) k k := fun c =>
  aux_eq_lem_7756 fun v => by
    rcases eq_or_ne (k a) c with rfl | ne
    · rw [aux_eq_lem_14912, Submodule.add_mem_iff_left _ (Submodule.smul_mem _ _ h)]
    · refine ⟨fun H => ?_, fun H => ?_⟩
      · rwa [aux_eq_lem_13499 u ((aux_eq_lem_7842 a u v).symm.trans (aux_iff_lem_519.1 H a ne))] at H
      · rwa [aux_eq_lem_13499 u (aux_iff_lem_519.1 H a ne)]

def aux_sym_7439 (b : ℕ) (u : (ZMod (p ^ (m + 1)))ˣ) : aux_sym_2902 p m :=
  aux_sym_7945.auxDef_4147 (Finsupp.lapply b) ((u.1 - 1) • aux_sym_253 b) (by simp)
    ((eventually_gt_atTop b).mono fun l hl => by simp [Finsupp.single_eq_of_ne hl.ne])
variable {a b l : ℕ} (u : (ZMod (p ^ (m + 1)))ˣ)
theorem aux_eq_lem_12155 (v : aux_sym_7019 p m) : (aux_sym_7439 b u).1 v = v + v b • (u.1 - 1) • aux_sym_253 b := aux_sym_7945.aux_eq_lem_9168 _ _ v
theorem aux_eq_lem_5021 (v : aux_sym_7019 p m) : (aux_sym_7439 b u).1 v b = u * v b := by
  simp [aux_eq_lem_12155, sub_mul, mul_comm (v b)]
theorem aux_eq_lem_12909 (h : l ≠ b) (v : aux_sym_7019 p m) : (aux_sym_7439 b u).1 v l = v l := by
  simp [aux_eq_lem_12155, Finsupp.single_eq_of_ne h]
theorem aux_eq_lem_759 : (aux_sym_7439 b u).1 (aux_sym_253 b) = u.1 • aux_sym_253 b := by
  rw [aux_eq_lem_12155, Finsupp.single_eq_same, one_smul, sub_smul, one_smul, add_sub_cancel]
theorem aux_eq_lem_13348 (h : l ≠ b) : (aux_sym_7439 b u).1 (aux_sym_253 l) = aux_sym_253 l := by
  rw [aux_eq_lem_12155, Finsupp.single_eq_of_ne h.symm, zero_smul, add_zero]
theorem aux_iff_lem_1253 (v : aux_sym_7019 p m) (l : ℕ) : (aux_sym_7439 b u).1 v l = 0 ↔ v l = 0 := by
  rcases eq_or_ne l b with rfl | h
  · rw [aux_eq_lem_5021, Units.mul_right_eq_zero]
  · rw [aux_eq_lem_12909 u h]
theorem aux_lem_10357 (b : ℕ) (k : ℕ →₀ ℤ) : AuxNs1569 (aux_sym_7439 b u) k k := fun _ =>
  aux_eq_lem_7756 fun v => by simp only [aux_iff_lem_519, aux_iff_lem_1253]

def aux_sym_6844 (p m a b : ℕ) : aux_sym_2902 p m :=
  ⟨Finsupp.domLCongr (Equiv.swap a b), ((eventually_ne_atTop a).and (eventually_ne_atTop b)).mono fun l hl => by
    rw [Finsupp.domLCongr_single, Equiv.swap_apply_of_ne_of_ne hl.1 hl.2]⟩
theorem aux_eq_lem_14409 (a b l : ℕ) : (aux_sym_6844 p m a b).1 (aux_sym_253 l) = aux_sym_253 (Equiv.swap a b l) := Finsupp.domLCongr_single ..

theorem aux_eq_lem_329 (h : a ≠ b) : ∃ g : aux_sym_2902 p m, aux_sym_1256.aux_sym_53 g 0 = aux_sym_253 a ∧ aux_sym_1256.aux_sym_53 g 1 = aux_sym_253 b := by
  refine ⟨aux_sym_6844 p m 0 a * aux_sym_6844 p m 1 (Equiv.swap 0 a b), ?_, ?_⟩
  · have : Equiv.swap 0 a b ≠ 0 := fun e => h (by simpa using (Equiv.swap_apply_eq_iff.1 e).symm)
    rw [aux_sym_1256.aux_sym_53, aux_sym_2902.aux_eq_lem_179, aux_eq_lem_14409, Equiv.swap_apply_of_ne_of_ne zero_ne_one this.symm, aux_eq_lem_14409,
      Equiv.swap_apply_left]
  · rw [aux_sym_1256.aux_sym_53, aux_sym_2902.aux_eq_lem_179, aux_eq_lem_14409, Equiv.swap_apply_left, aux_eq_lem_14409, Equiv.swap_apply_self]

end aux_sym_4249.AuxNs4096
