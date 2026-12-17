module
public import Proofs.Measure.MeasureGaloisNumberField69
public import Proofs.Measure.MeasureFilterNnreal14
public import Proofs.ZMod.ZmodFinsetCard20

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2492
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def aux_sym_9137 {ι : Type} (q₀ q₁ : ℕ) (q : ι → ℕ) : Option (Option ι) → ℕ
  | none => q₀
  | some none => q₁
  | some (some z) => q z

instance h_step_16858 {ι : Type} (q₀ q₁ : ℕ) (q : ι → ℕ) [NeZero q₀] [NeZero q₁] [∀ z, NeZero (q z)]
    (i : Option (Option ι)) : NeZero (aux_sym_9137 q₀ q₁ q i) := by
  rcases i with _ | _ | z <;> simp only [aux_sym_9137] <;> infer_instance

def aux_sym_10778 {ι : Type} (a₀ a₁ : aux_sym_4209 L) (a : ι → aux_sym_4209 L) : Option (Option ι) → aux_sym_4209 L
  | none => a₀
  | some none => a₁
  | some (some z) => a z

def aux_sym_10491 {D ι : Type} {q₀ q₁ : ℕ} {q : ι → ℕ} (X₀ : aux_sym_1797 → aux_sym_8728 D q₀) (X₁ : aux_sym_1797 → aux_sym_8728 D q₁)
    (X : ∀ z, aux_sym_1797 → aux_sym_8728 D (q z)) : ∀ i, aux_sym_1797 → aux_sym_8728 D (aux_sym_9137 q₀ q₁ q i)
  | none => X₀
  | some none => X₁
  | some (some z) => X z

theorem aux_lem_33213 (E : AuxNs3964 L) {m q : ℕ} {a : aux_sym_4209 L} (h : E.AuxNs2627 m a q) :
    AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m a :=
  ⟨h.1, h.2.1, E.g, E.aux_sym_7415, E.fld_2971, h.2.2.2.1⟩

theorem aux_lem_33504 (E : AuxNs3964 L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a₀ a₁ : aux_sym_4209 L)
    (a : ι → aux_sym_4209 L) (q₀ q₁ : ℕ) [NeZero q₀] [NeZero q₁] (q : ι → ℕ) [∀ z, NeZero (q z)]
    (X₀ : aux_sym_1797 → aux_sym_8728 E.w.D q₀) (X₁ : aux_sym_1797 → aux_sym_8728 E.w.D q₁) (X : ∀ z, aux_sym_1797 → aux_sym_8728 E.w.D (q z))
    (hF : ∀ i, E.AuxNs2627 m (aux_sym_10778 a₀ a₁ a i) (aux_sym_9137 q₀ q₁ q i)) (hU : E.auxDef_4480 (aux_sym_10491 X₀ X₁ X)) :
    E.ℛ.aux_sym_3555 a₀ q₀ X₀ ⊞₂ E.ℛ.aux_sym_3555 a₁ q₁ X₁ ⊞₂ E.finsetDef_88 a q X =
      E.finsetDef_88 (aux_sym_10778 a₀ a₁ a) (aux_sym_9137 q₀ q₁ q) (aux_sym_10491 X₀ X₁ X) := by
  classical
  have := E.w.aux_lem_6289
  set u : Option (Option ι) → E.w.W.M.F :=
    fun i => E.ℛ.aux_sym_3555 (aux_sym_10778 a₀ a₁ a i) (aux_sym_9137 q₀ q₁ q i) (aux_sym_10491 X₀ X₁ X i) with hu
  obtain ⟨h_step_54534, h_step_23585⟩ := (aux_iff_lem_1763 (E := fun i => aux_sym_10491 X₀ X₁ X i)).1 hU
  have hN : ∀ i, AuxNs3846 (u i) ∧ aux_sym_34 (aux_sym_10491 X₀ X₁ X i) (u i) := fun i =>
    ⟨E.ℛ.aux_sym_3123 _ (aux_lem_33213 E (hF i)) (hF i).2.2.2.2 (h_step_54534 i),
      E.ℛ.fix _ (aux_lem_33213 E (hF i)) (hF i).2.2.2.2 (h_step_54534 i)⟩
  let Z : Option (Option ι) → aux_sym_1797 → (Σ i, aux_sym_8728 E.w.D (aux_sym_9137 q₀ q₁ q i)) := fun i ω => ⟨i, aux_sym_10491 X₀ X₁ X i ω⟩
  have hfix : ∀ i, aux_sym_34 (Z i) (u i) := by
    intro i g hg
    apply (hN i).2 g
    funext ω
    have h1 := congrFun hg ω
    exact eq_of_heq (Sigma.mk.inj_iff.1 h1).2
  have h_step_29347 : AuxNs2970 fun i : (Finset.univ : Finset (Option (Option ι))) => aux_sym_10491 X₀ X₁ X i.1 := by
    refine ⟨fun i => h_step_23585.1 i.1, fun cc => ?_⟩
    have h1 := h_step_23585.2 (fun i => cc ⟨i, Finset.mem_univ i⟩)
    have e1 : (fun ω => ∀ α : (Finset.univ : Finset (Option (Option ι))), aux_sym_10491 X₀ X₁ X α.1 ω = cc α) =
        fun ω => ∀ i, aux_sym_10491 X₀ X₁ X i ω = cc ⟨i, Finset.mem_univ i⟩ := by
      funext ω
      exact propext ⟨fun h i => h ⟨i, Finset.mem_univ i⟩, fun h α => h α.1⟩
    rw [e1, h1]
    exact (Fintype.prod_equiv (Equiv.subtypeUnivEquiv (fun i => Finset.mem_univ i))
      (fun α => aux_sym_297 fun ω => aux_sym_10491 X₀ X₁ X α.1 ω = cc α) _ (fun α => rfl)).symm
  have aux_sym_5944 : AuxNs2970 fun i : (Finset.univ : Finset (Option (Option ι))) => Z i :=
    aux_sym_9833.aux_lem_30452 h_step_29347 (fun α x => (⟨α.1, x⟩ : Σ i, aux_sym_8728 E.w.D (aux_sym_9137 q₀ q₁ q i)))
  have aux_sym_10493 : aux_sym_7945.AuxNs3828 Finset.univ u :=
    aux_sym_7945.aux_lem_18019 aux_sym_5944 (fun i _ => ⟨(hN i).1, hfix i⟩)
  have h_step_10179 : (Finset.univ.erase none).erase (some none) =
      (Finset.univ : Finset ι).map ⟨fun z => some (some z), fun x y h => by simpa using h⟩ := by
    ext i
    rcases i with _ | _ | z
    · simp
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, true_and, ne_eq, not_true_eq_false,
        false_and, false_iff, not_exists]
      exact fun x h => Option.some_ne_none x (Option.some.inj h)
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, true_and, ne_eq]
      exact ⟨fun _ => ⟨z, rfl⟩, fun _ => ⟨by simp, by simp⟩⟩
  unfold AuxNs3964.finsetDef_88
  change _ = aux_sym_4518 Finset.univ u
  rw [aux_sym_10493.aux_eq_lem_7357 (Finset.mem_univ none) (Finset.mem_univ (some none)) (by simp), h_step_10179,
    (aux_sym_10493.mono (Finset.subset_univ _)).map]
  rfl

theorem aux_lem_451 (E : AuxNs3964 L) {ι : Type} [Fintype ι] {κ : ℕ} (h : (Fintype.card ι : ℝ) ≤ E.Z ^ κ) :
    (Fintype.card (Option (Option ι)) : ℝ) ≤ E.Z ^ (κ + 1) := by
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h1 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
  simp only [Fintype.card_option]
  push_cast
  rw [pow_succ]
  nlinarith

theorem aux_lem_20384 (E : AuxNs3964 L) {m r e : ℕ} (h : E.AuxNs421 m r (E.P ^ e)) (h' : E.AuxNs421 m r (E.P ^ e * E.Υ ^ 4)) :
    E.AuxNs421 m r (E.P ^ e * E.Υ ^ 2) := by
  have h_step_2954 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have h2 : E.P ^ e ≤ E.P ^ e * E.Υ ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  have h3 : E.P ^ e * E.Υ ^ 2 * E.Υ ≤ E.P ^ e * E.Υ ^ 4 := by
    rw [mul_assoc, ← pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h_step_2954 (by norm_num))
  have h4 : E.P ^ e * E.Υ ^ 4 ≤ E.P ^ e * E.Υ ^ 4 * E.Υ := Nat.le_mul_of_pos_right _ h_step_2954
  refine ⟨le_trans h.1 (by exact_mod_cast h2), le_trans h.2.1 h2, Or.inl ?_⟩
  rcases h'.2.2 with h5 | h5
  · exact le_trans h3 (le_trans h4 h5)
  · exact h5 ▸ h3

theorem aux_eq_lem_55 {N r P : ℕ} [NeZero N] (h : P ^ r ∣ N) (x : ZMod N) :
    ((x.val : ℕ) : ZMod (P ^ r)) = ZMod.castHom h (ZMod (P ^ r)) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

theorem of_option_lem_12 (E : AuxNs3964 L) {ι : Type} {r e : ℕ} (aux_sym_8919 : r ≤ e)
    (X : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e))
    (H H' : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e))
    (i : Option (Option ι)) (o : aux_sym_1797) :
    E.aux_sym_81 r (aux_sym_10491 (q := fun _ => E.P ^ e) (E.aux_sym_10502 X Y)
        (E.zmodDef_105 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T i) o =
      E.aux_sym_81 r (aux_sym_10491 (q := fun _ => E.P ^ e) (E.aux_sym_10502 (E.zmodDef_105 r Y H (E.P ^ e * E.Υ ^ 4)) X)
        (E.zmodDef_105 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T i) o := by
  rcases i with _ | _ | z
  · have aux_sym_1538 : E.P ^ r ∣ E.P ^ e * E.Υ ^ 2 := Dvd.dvd.mul_right (pow_dvd_pow _ aux_sym_8919) _
    have aux_sym_5488 : E.P ^ r ∣ E.P ^ e * E.Υ ^ 4 := Dvd.dvd.mul_right (pow_dvd_pow _ aux_sym_8919) _
    funext j
    change E.aux_sym_81 (q := E.P ^ e * E.Υ ^ 2) r (E.aux_sym_10502 X Y) o j =
      E.aux_sym_81 (q := E.P ^ e * E.Υ ^ 4) r (E.aux_sym_10502 (E.zmodDef_105 r Y H (E.P ^ e * E.Υ ^ 4)) X) o j
    rw [MeasureGaloisNs80.zmod_eq_lem_172, MeasureGaloisNs80.zmod_eq_lem_172]
    simp only [AuxNs3964.aux_sym_10502, AuxNs3964.zmodDef_105]
    rw [aux_eq_lem_55 aux_sym_1538, aux_eq_lem_55 aux_sym_5488, map_add, map_add, map_natCast, map_natCast, MeasureGaloisNs80.zmod_eq_lem_172,
      ← aux_eq_lem_55 aux_sym_1538]
    push_cast
    rw [map_natCast, ZMod.natCast_zmod_val, ← Nat.cast_pow, ZMod.natCast_self, zero_mul, add_zero, add_comm]
  · rfl
  · rfl

end aux_sym_10207.AuxNs3964.AuxNs2492

end
