module
public import Proofs.ZMod.ZmodDefs

@[expose] public section

open scoped BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256

namespace AuxNs1641
variable (L : AuxNs1641)

private def zmodDef_257 (t : ℤ) (y : ∀ k : ℕ, ZMod (L.aux_sym_10933 k)) : ℕ → ℤ
  | 0 => t
  | j + 1 => (((((y (L.n - (j + 1))).val : ℕ) : ℤ) + (L.q₀ : ℤ) * zmodDef_257 t y j : ℤ) :
      ZMod (L.aux_sym_10933 (L.n - (j + 1)))).val

private theorem aux_eq_lem_3661 (top : aux_sym_1797 → ℤ) (ω : aux_sym_1797) (j : ℕ) :
    L.auxDef_10113 top j ω = L.zmodDef_257 (top ω) (fun k => L.X k ω) j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [auxDef_10113, zmodDef_257, ih, aux_sym_1850]

private theorem eq_of_zmod_lem_66 (t : ℤ) {y y' : ∀ k : ℕ, ZMod (L.aux_sym_10933 k)} {j : ℕ} (hj : j ≤ L.n)
    (h : ∀ m, L.n - j ≤ m → m < L.n → y m = y' m) : L.zmodDef_257 t y j = L.zmodDef_257 t y' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h' : ∀ m, L.n - j ≤ m → m < L.n → y m = y' m := fun m h1 h2 => h m (by omega) h2
    simp only [zmodDef_257, ih (by omega) h', h (L.n - (j + 1)) le_rfl (by omega)]

private theorem zmod_lem_125 (t : ℤ) (y : ∀ k : ℕ, ZMod (L.aux_sym_10933 k)) {k : ℕ} (hk : k < L.n) :
    L.zmodDef_257 t y (L.n - k) =
      (((((y k).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.zmodDef_257 t y (L.n - (k + 1)) : ℤ) : ZMod (L.aux_sym_10933 k)).val := by
  obtain ⟨j, hj⟩ : ∃ j, L.n - k = j + 1 := ⟨L.n - k - 1, by omega⟩
  have hk' : k = L.n - (j + 1) := by omega
  have hj' : L.n - (k + 1) = j := by omega
  rw [hj, hj']
  subst hk'
  rfl

private theorem le_of_zmod_lem_44 (t : ℤ) (y : ∀ k : ℕ, ZMod (L.aux_sym_10933 k)) {k : ℕ} (hk : k < L.n) :
    0 ≤ L.zmodDef_257 t y (L.n - k) ∧ L.zmodDef_257 t y (L.n - k) < L.aux_sym_10933 k := by
  rw [L.zmod_lem_125 t y hk]
  exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩

private theorem zmod_lem_97 (t : ℤ) (y : ∀ k : ℕ, ZMod (L.aux_sym_10933 k)) {k : ℕ} (hk : k < L.n) :
    ((L.zmodDef_257 t y (L.n - k) : ℤ) : ZMod (L.aux_sym_10933 k)) =
      y k + (L.q₀ : ZMod (L.aux_sym_10933 k)) * ((L.zmodDef_257 t y (L.n - (k + 1)) : ℤ) : ZMod (L.aux_sym_10933 k)) := by
  rw [L.zmod_lem_125 t y hk]
  push_cast
  simp [ZMod.natCast_zmod_val]

private abbrev AuxNs1109 : Type :=
  ((k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) × ZMod ((L.q₀ : ℕ) ^ L.b₀) ×
    ZMod ((L.q₀ : ℕ) ^ L.b₁) × (Fin L.N → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀))

private def aux_sym_6351 (ω : aux_sym_1797) : L.AuxNs1109 := ((fun k : Fin L.n => L.X k ω), L.Z ω, L.R ω, fun j : Fin L.N => (L.aux_sym_491 j ω, L.aux_sym_1100 j ω))

private def zmodDef_286 (x : (k : Fin L.n) → ZMod (L.aux_sym_10933 k)) : ∀ k : ℕ, ZMod (L.aux_sym_10933 k) :=
  fun k => if h : k < L.n then x ⟨k, h⟩ else 0

private def aux_decl_26 (t : L.AuxNs1109) : L.AuxNs1109 :=
  ((fun k : Fin L.n => ((L.zmodDef_257 0 (L.zmodDef_286 t.1) (L.n - k) : ℤ) : ZMod (L.aux_sym_10933 k))), t.2.1, t.2.2.1, t.2.2.2)

private theorem aux_injective_lem_180 : Function.Injective L.aux_decl_26 := by
  rintro ⟨x, z, r, c⟩ ⟨x', z', r', c'⟩ h
  simp only [aux_decl_26, Prod.mk.injEq] at h
  obtain ⟨hx, rfl, rfl, rfl⟩ := h
  have key : ∀ k : Fin L.n, L.zmodDef_257 0 (L.zmodDef_286 x) (L.n - k) = L.zmodDef_257 0 (L.zmodDef_286 x') (L.n - k) := by
    intro k
    have e := congrFun hx k
    obtain ⟨h0, h1⟩ := L.le_of_zmod_lem_44 0 (L.zmodDef_286 x) k.2
    obtain ⟨h_step_51736, h_step_48525⟩ := L.le_of_zmod_lem_44 0 (L.zmodDef_286 x') k.2
    rw [ZMod.intCast_eq_intCast_iff'] at e
    rwa [Int.emod_eq_of_lt h0 h1, Int.emod_eq_of_lt h_step_51736 h_step_48525] at e
  have aux_sym_4918 : ∀ k : Fin L.n,
      L.zmodDef_257 0 (L.zmodDef_286 x) (L.n - (k + 1)) = L.zmodDef_257 0 (L.zmodDef_286 x') (L.n - (k + 1)) := by
    intro k
    by_cases hk : (k : ℕ) + 1 < L.n
    · exact key ⟨k + 1, hk⟩
    · have h0 : L.n - (k + 1) = 0 := by omega
      rw [h0]
      rfl
  refine Prod.ext ?_ rfl
  funext k
  have e := congrFun hx k
  rw [L.zmod_lem_97 0 (L.zmodDef_286 x) k.2, L.zmod_lem_97 0 (L.zmodDef_286 x') k.2, aux_sym_4918 k] at e
  have e' := add_right_cancel e
  simpa [zmodDef_286, k.2] using e'

private theorem aux_lem_434 (top : aux_sym_1797 → ℤ) {i : ℕ} (hi : i < L.n) (ω : aux_sym_1797) :
    L.small top i ω =
      (((((L.X i ω).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.small top (i + 1) ω : ℤ) : ZMod (L.aux_sym_10933 i)).val := by
  simp only [small, L.aux_eq_lem_3661]
  exact L.zmod_lem_125 (top ω) (fun k => L.X k ω) hi

private theorem aux_le_lem_418 (top : aux_sym_1797 → ℤ) {i : ℕ} (hi : i < L.n) (ω : aux_sym_1797) :
    0 ≤ L.small top i ω ∧ L.small top i ω < L.aux_sym_10933 i := by
  simp only [small, L.aux_eq_lem_3661]
  exact L.le_of_zmod_lem_44 _ _ hi

private theorem aux_eq_lem_4023 (top : aux_sym_1797 → ℤ) (ω : aux_sym_1797) : L.small top L.n ω = top ω := by
  simp [small, auxDef_10113]

private theorem aux_le_lem_5705 (ω : aux_sym_1797) : ∀ d k, L.n - k = d → k ≤ L.n →
    (∀ i, k ≤ i → i < L.n →
      L.small (aux_sym_1850 L.R) i ω = aux_sym_1850 (L.X i) ω + (L.q₀ : ℤ) * L.small (aux_sym_1850 L.R) (i + 1) ω) →
    L.small (fun _ => 0) k ω + (L.q₀ : ℤ) ^ (L.n - k) * aux_sym_1850 L.R ω = L.small (aux_sym_1850 L.R) k ω ∧
      0 ≤ L.small (fun _ => 0) k ω := by
  intro d
  induction d with
  | zero =>
    intro k hd hk _
    have aux_sym_11025 : k = L.n := by omega
    subst aux_sym_11025
    simp [aux_eq_lem_4023]
  | succ d ih =>
    intro k hd hk hno
    have aux_sym_11025 : k < L.n := by omega
    obtain ⟨h1, h2⟩ := ih (k + 1) (by omega) (by omega) (fun i hi1 aux_sym_3241 => hno i (by omega) aux_sym_3241)
    have hw := hno k le_rfl aux_sym_11025
    obtain ⟨-, h_step_43066⟩ := L.aux_le_lem_418 (aux_sym_1850 L.R) aux_sym_11025 ω
    have hR : 0 ≤ aux_sym_1850 L.R ω := by unfold aux_sym_1850; positivity
    have aux_sym_5406 : (L.q₀ : ℤ) ^ (L.n - k) = (L.q₀ : ℤ) * (L.q₀ : ℤ) ^ (L.n - (k + 1)) := by
      rw [← pow_succ']
      congr 1
      omega
    have ha0 : 0 ≤ (((L.X k ω).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.small (fun _ => 0) (k + 1) ω :=
      add_nonneg (by positivity) (mul_nonneg (by positivity) h2)
    have h_step_19706 : (((L.X k ω).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.small (fun _ => 0) (k + 1) ω +
        (L.q₀ : ℤ) ^ (L.n - k) * aux_sym_1850 L.R ω = L.small (aux_sym_1850 L.R) k ω := by
      rw [hw, aux_sym_5406, ← h1]
      simp only [aux_sym_1850]
      ring
    have hq : 0 ≤ (L.q₀ : ℤ) ^ (L.n - k) * aux_sym_1850 L.R ω := mul_nonneg (by positivity) hR
    have halt : (((L.X k ω).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.small (fun _ => 0) (k + 1) ω < L.aux_sym_10933 k := by
      linarith
    have hs0 : L.small (fun _ => 0) k ω =
        (((L.X k ω).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.small (fun _ => 0) (k + 1) ω := by
      rw [L.aux_lem_434 _ aux_sym_11025, ZMod.val_intCast, Int.emod_eq_of_lt ha0 halt]
    rw [hs0]
    exact ⟨h_step_19706, ha0⟩

private theorem aux_le_lem_857 {A B : aux_sym_1797 → Prop} (h : ∀ ω, A ω → B ω) : aux_sym_297 A ≤ aux_sym_297 B := by
  unfold aux_sym_297
  exact MeasureTheory.measureReal_mono (fun ω hω => h ω hω)

private theorem sum_le_lem_174 (s : Finset ℕ) (A : ℕ → aux_sym_1797 → Prop) :
    aux_sym_297 (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, aux_sym_297 (A i) := by
  unfold aux_sym_297
  have e : {ω | ∃ i ∈ s, A i ω} = ⋃ i ∈ s, {ω | A i ω} := by
    ext ω
    simp
  rw [e]
  exact MeasureTheory.measureReal_biUnion_finset_le s _

private theorem aux_le_lem_6905 {i : ℕ} (hi : i + 1 < L.n) :
    ((L.q₀ : ℕ) : ℝ) * ((L.aux_sym_10933 (i + 1) : ℕ) : ℝ) * ((L.u : ℕ) : ℝ) ≤ ((L.aux_sym_10933 i : ℕ) : ℝ) := by
  have hq : (1 : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) := by exact_mod_cast L.q₀.2.one_lt.le
  simp only [aux_sym_10933, u, Nat.cast_pow]
  rw [← pow_succ', ← pow_add]
  apply pow_le_pow_right₀ hq
  obtain ⟨t, ht⟩ : ∃ t, L.n - i - 1 = t + 1 := ⟨L.n - i - 2, by omega⟩
  have ht' : L.n - (i + 1) - 1 = t := by omega
  rw [ht, ht']
  nlinarith [L.aux_sym_8662]

private theorem aux_lem_374 {i : ℕ} (hi : i + 1 = L.n) :
    ((L.q₀ : ℕ) : ℝ) * ((L.q₀ : ℕ) : ℝ) ^ L.b₁ * ((L.u : ℕ) : ℝ) ≤ ((L.aux_sym_10933 i : ℕ) : ℝ) := by
  have hq : (1 : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) := by exact_mod_cast L.q₀.2.one_lt.le
  simp only [aux_sym_10933, u, Nat.cast_pow]
  rw [← pow_succ', ← pow_add]
  apply pow_le_pow_right₀ hq
  have h0 : L.n - i - 1 = 0 := by omega
  rw [h0]
  nlinarith [L.fld_2715, L.aux_sym_8662]

private theorem aux_eq_lem_3387 {i : ℕ} (hi : i < L.n) (ω : aux_sym_1797) :
    L.small (aux_sym_1850 L.R) i ω = aux_sym_1850 (aux_sym_76 (L.X i) (fun ω => (L.q₀ : ℤ) * L.small (aux_sym_1850 L.R) (i + 1) ω)) ω := by
  rw [L.aux_lem_434 _ hi]
  simp only [aux_sym_1850, aux_sym_76]
  congr 2
  push_cast
  simp [ZMod.natCast_zmod_val]

private theorem aux_le_lem_893 {i : ℕ} (hi : i < L.n) :
    aux_sym_297 (fun ω => L.small (aux_sym_1850 L.R) i ω ≠ aux_sym_1850 (L.X i) ω + (L.q₀ : ℤ) * L.small (aux_sym_1850 L.R) (i + 1) ω) ≤
      1 / ((L.u : ℕ) : ℝ) := by
  classical
  let e := ((Equiv.piSplitAt (⟨i, hi⟩ : Fin L.n)
      (fun k : Fin L.n => ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀)))).prodCongr
      (Equiv.refl (ZMod ((L.q₀ : ℕ) ^ L.b₀) × ZMod ((L.q₀ : ℕ) ^ L.b₁) ×
        (Fin L.N → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀))))).trans (Equiv.prodAssoc _ _ _)
  have h_step_27866 : AuxNs2909 fun ω => e (L.aux_sym_6351 ω) := aux_sym_1069.aux_lem_17925 L.aux_sym_4795 e
  obtain ⟨h_step_33693, -, hind⟩ :=
    (aux_sym_3104 (E := fun ω => (e (L.aux_sym_6351 ω)).1) (E' := fun ω => (e (L.aux_sym_6351 ω)).2)).mp h_step_27866
  set V : aux_sym_1797 → ℤ := fun ω => (L.q₀ : ℤ) * L.small (aux_sym_1850 L.R) (i + 1) ω with hV
  have hF : auxDef_10189 V (fun ω => (e (L.aux_sym_6351 ω)).2) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun p => p.2.2.1) h
    have hR : L.R ω = L.R ω' := h2
    simp only [hV]
    congr 1
    simp only [small, L.aux_eq_lem_3661]
    rw [show aux_sym_1850 L.R ω = aux_sym_1850 L.R ω' by simp only [aux_sym_1850, hR]]
    apply L.eq_of_zmod_lem_66 _ (by omega)
    intro m hm1 aux_sym_3668
    exact congrFun h1 ⟨⟨m, aux_sym_3668⟩, by
      intro hc
      have := congrArg Fin.val hc
      simp at this
      omega⟩
  have h_step_46029 : AuxNs2909 (L.X i) := h_step_33693
  have h_step_23585 : Indep (L.X i) V := hind.mono (fun _ _ h => h) hF
  have hpos : (0 : ℝ) < ((L.aux_sym_10933 i : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos L.q₀.2.pos _)
  have hu : (0 : ℝ) < ((L.u : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos L.q₀.2.pos _)
  have aux_sym_398 : (fun ω => L.small (aux_sym_1850 L.R) i ω ≠ aux_sym_1850 (L.X i) ω + (L.q₀ : ℤ) * L.small (aux_sym_1850 L.R) (i + 1) ω) =
      fun ω => aux_sym_1850 (aux_sym_76 (L.X i) V) ω ≠ aux_sym_1850 (L.X i) ω + V ω := by
    funext ω
    rw [L.aux_eq_lem_3387 hi ω]
  rw [aux_sym_398]
  rcases Nat.lt_or_ge (i + 1) L.n with hlt | aux_sym_1561
  · have hm : ∀ ω, |(V ω : ℝ)| ≤ ((L.q₀ : ℕ) : ℝ) * ((L.aux_sym_10933 (i + 1) : ℕ) : ℝ) := by
      intro ω
      obtain ⟨h0, h1⟩ := L.aux_le_lem_418 (aux_sym_1850 L.R) hlt ω
      have h_step_51736 : (0 : ℝ) ≤ (L.small (aux_sym_1850 L.R) (i + 1) ω : ℝ) := by exact_mod_cast h0
      have h_step_48525 : (L.small (aux_sym_1850 L.R) (i + 1) ω : ℝ) ≤ ((L.aux_sym_10933 (i + 1) : ℕ) : ℝ) := by exact_mod_cast h1.le
      simp only [hV]
      push_cast at h_step_48525 ⊢
      rw [abs_of_nonneg (mul_nonneg (by positivity) h_step_51736)]
      exact mul_le_mul_of_nonneg_left h_step_48525 (by positivity)
    refine (aux_le_lem_4354 h_step_46029 h_step_23585 hm).trans ?_
    rw [div_le_iff₀ hpos, one_div, inv_mul_eq_div, le_div_iff₀ hu]
    exact L.aux_le_lem_6905 hlt
  · have aux_sym_7472 : i + 1 = L.n := by omega
    have hm : ∀ ω, |(V ω : ℝ)| ≤ ((L.q₀ : ℕ) : ℝ) * ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by
      intro ω
      simp only [hV]
      rw [aux_sym_7472, L.aux_eq_lem_4023]
      have h0 : (0 : ℝ) ≤ (aux_sym_1850 L.R ω : ℝ) := by unfold aux_sym_1850; positivity
      have h1 : (aux_sym_1850 L.R ω : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by
        unfold aux_sym_1850
        have := ZMod.val_lt (L.R ω)
        exact_mod_cast this.le
      push_cast
      rw [abs_of_nonneg (mul_nonneg (by positivity) h0)]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    refine (aux_le_lem_4354 h_step_46029 h_step_23585 hm).trans ?_
    rw [div_le_iff₀ hpos, one_div, inv_mul_eq_div, le_div_iff₀ hu]
    exact L.aux_lem_374 aux_sym_7472

theorem aux_le_lem_2707 : ∃ γ : auxDef_4947,
    (∀ k < L.n, aux_decl_574 γ (L.X k) = aux_sym_4713 (L.aux_sym_10933 k) (L.small (fun _ => 0) k)) ∧ aux_decl_574 γ L.R = L.R ∧
      aux_decl_574 γ L.Z = L.Z ∧ (∀ j < L.N, aux_decl_574 γ (L.aux_sym_491 j) = L.aux_sym_491 j ∧ aux_decl_574 γ (L.aux_sym_1100 j) = L.aux_sym_1100 j) ∧
      ∀ k < L.n, aux_sym_297 (fun ω => aux_sym_1850 (aux_decl_574 γ (aux_sym_76 (L.X k) fun ω => (L.q₀ : ℤ) ^ (L.n - k) * aux_sym_1850 L.R ω)) ω ≠
        L.small (aux_sym_1850 L.R) k ω) ≤ L.n / (L.u : ℝ) := by
  classical
  let e : L.AuxNs1109 ≃ L.AuxNs1109 := Equiv.ofBijective L.aux_decl_26 L.aux_injective_lem_180.bijective_of_finite
  have hU : AuxNs2909 fun ω => e (L.aux_sym_6351 ω) := aux_sym_1069.aux_lem_17925 L.aux_sym_4795 e
  obtain ⟨γ, hγ⟩ := conj' L.aux_sym_4795.1 hU.1 (aux_sym_1069.aux_lem_22646 L.aux_sym_4795 hU)
  have hc : ∀ ω, L.aux_sym_6351 (γ.1.symm ω) = L.aux_decl_26 (L.aux_sym_6351 ω) := fun ω => congrFun hγ ω
  have hX : ∀ k < L.n, aux_decl_574 γ (L.X k) = aux_sym_4713 (L.aux_sym_10933 k) (L.small (fun _ => 0) k) := by
    intro k hk
    funext ω
    have h1 := congrArg (fun t : L.AuxNs1109 => t.1 ⟨k, hk⟩) (hc ω)
    change L.X k (γ.1.symm ω) = ((L.small (fun _ => 0) k ω : ℤ) : ZMod (L.aux_sym_10933 k))
    refine h1.trans ?_
    change ((L.zmodDef_257 0 (L.zmodDef_286 (fun k : Fin L.n => L.X k ω)) (L.n - k) : ℤ) : ZMod (L.aux_sym_10933 k)) = _
    congr 1
    simp only [small, L.aux_eq_lem_3661]
    exact L.eq_of_zmod_lem_66 0 (by omega) (fun m _ aux_sym_3668 => by simp [zmodDef_286, aux_sym_3668])
  have hR : aux_decl_574 γ L.R = L.R := funext fun ω => congrArg (fun t : L.AuxNs1109 => t.2.2.1) (hc ω)
  have aux_sym_5944 : aux_decl_574 γ L.Z = L.Z := funext fun ω => congrArg (fun t : L.AuxNs1109 => t.2.1) (hc ω)
  have hcop : ∀ j < L.N, aux_decl_574 γ (L.aux_sym_491 j) = L.aux_sym_491 j ∧ aux_decl_574 γ (L.aux_sym_1100 j) = L.aux_sym_1100 j := fun j hj =>
    ⟨funext fun ω => congrArg (fun t : L.AuxNs1109 => (t.2.2.2 ⟨j, hj⟩).1) (hc ω),
      funext fun ω => congrArg (fun t : L.AuxNs1109 => (t.2.2.2 ⟨j, hj⟩).2) (hc ω)⟩
  refine ⟨γ, hX, hR, aux_sym_5944, hcop, ?_⟩
  intro k hk
  have h_step_52168 : ∀ ω, (∀ i, k ≤ i → i < L.n →
      L.small (aux_sym_1850 L.R) i ω = aux_sym_1850 (L.X i) ω + (L.q₀ : ℤ) * L.small (aux_sym_1850 L.R) (i + 1) ω) →
      aux_sym_1850 (aux_decl_574 γ (aux_sym_76 (L.X k) fun ω => (L.q₀ : ℤ) ^ (L.n - k) * aux_sym_1850 L.R ω)) ω = L.small (aux_sym_1850 L.R) k ω := by
    intro ω hno
    obtain ⟨h1, -⟩ := L.aux_le_lem_5705 ω (L.n - k) k rfl hk.le hno
    have h_step_6856 : L.X k (γ.1.symm ω) = ((L.small (fun _ => 0) k ω : ℤ) : ZMod (L.aux_sym_10933 k)) :=
      congrFun (hX k hk) ω
    have h_step_54800 : L.R (γ.1.symm ω) = L.R ω := congrFun hR ω
    obtain ⟨h_step_18787, h_step_50005⟩ := L.aux_le_lem_418 (aux_sym_1850 L.R) hk ω
    change ((((L.X k (γ.1.symm ω) +
      (((L.q₀ : ℤ) ^ (L.n - k) * aux_sym_1850 L.R (γ.1.symm ω) : ℤ) : ZMod (L.aux_sym_10933 k))).val : ℕ) : ℤ)) = _
    rw [h_step_6856, show aux_sym_1850 L.R (γ.1.symm ω) = aux_sym_1850 L.R ω by simp only [aux_sym_1850, h_step_54800], ← Int.cast_add, h1,
      ZMod.val_intCast, Int.emod_eq_of_lt h_step_18787 h_step_50005]
  calc aux_sym_297 (fun ω => aux_sym_1850 (aux_decl_574 γ (aux_sym_76 (L.X k) fun ω => (L.q₀ : ℤ) ^ (L.n - k) * aux_sym_1850 L.R ω)) ω ≠
        L.small (aux_sym_1850 L.R) k ω)
      ≤ aux_sym_297 (fun ω => ∃ i ∈ Finset.Ico k L.n,
          L.small (aux_sym_1850 L.R) i ω ≠ aux_sym_1850 (L.X i) ω + (L.q₀ : ℤ) * L.small (aux_sym_1850 L.R) (i + 1) ω) := by
        apply aux_le_lem_857
        intro ω hω
        by_contra hno
        push_neg at hno
        exact hω (h_step_52168 ω fun i h1 h2 => hno i (Finset.mem_Ico.mpr ⟨h1, h2⟩))
    _ ≤ ∑ i ∈ Finset.Ico k L.n, aux_sym_297 (fun ω =>
          L.small (aux_sym_1850 L.R) i ω ≠ aux_sym_1850 (L.X i) ω + (L.q₀ : ℤ) * L.small (aux_sym_1850 L.R) (i + 1) ω) :=
        sum_le_lem_174 _ _
    _ ≤ ∑ i ∈ Finset.Ico k L.n, 1 / ((L.u : ℕ) : ℝ) :=
        Finset.sum_le_sum fun i hi => L.aux_le_lem_893 (Finset.mem_Ico.mp hi).2
    _ ≤ L.n / (L.u : ℝ) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one_div]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast Nat.sub_le _ _

end AuxNs1641
end aux_sym_9833
