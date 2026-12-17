module

public import Proofs.Galois.GaloisNumberFieldAlgHomDefs3
public import Proofs.ZMod.ZmodFinsetCardLe6

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_4249.aux_sym_1256

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace AuxNs6046
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : AuxNs6046 b c)

private def auxDef_8801 (t : 𝓞 L) (y : ∀ k : ℕ, aux_sym_8728 D (G.aux_sym_10933 k)) : ℕ → 𝓞 L
  | 0 => t
  | j + 1 => aux_sym_1850 b (zmodDef_268 b (G.aux_sym_10933 (G.n - (j + 1)))
      (aux_sym_1850 b (y (G.n - (j + 1))) + G.π (G.n - (j + 1)) * auxDef_8801 t y j))

private theorem aux_eq_lem_7533 (top : aux_sym_1797 → 𝓞 L) (ω : aux_sym_1797) (j : ℕ) :
    G.auxDef_10113 top j ω = G.auxDef_8801 (top ω) (fun k => G.X k ω) j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [auxDef_10113, auxDef_8801, ih]

private theorem aux_eq_lem_1780 (t : 𝓞 L) {y y' : ∀ k : ℕ, aux_sym_8728 D (G.aux_sym_10933 k)} {j : ℕ} (hj : j ≤ G.n)
    (h : ∀ m, G.n - j ≤ m → m < G.n → y m = y' m) : G.auxDef_8801 t y j = G.auxDef_8801 t y' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h' : ∀ m, G.n - j ≤ m → m < G.n → y m = y' m := fun m h1 h2 => h m (by omega) h2
    simp only [auxDef_8801, ih (by omega) h', h (G.n - (j + 1)) le_rfl (by omega)]

private theorem aux_lem_6391 (t : 𝓞 L) (y : ∀ k : ℕ, aux_sym_8728 D (G.aux_sym_10933 k)) {k : ℕ} (hk : k < G.n) :
    G.auxDef_8801 t y (G.n - k) =
      aux_sym_1850 b (zmodDef_268 b (G.aux_sym_10933 k) (aux_sym_1850 b (y k) + G.π k * G.auxDef_8801 t y (G.n - (k + 1)))) := by
  obtain ⟨j, hj⟩ : ∃ j, G.n - k = j + 1 := ⟨G.n - k - 1, by omega⟩
  have hk' : k = G.n - (j + 1) := by omega
  have hj' : G.n - (k + 1) = j := by omega
  rw [hj, hj']
  subst hk'
  rfl

private theorem aux_lem_33140 (t : 𝓞 L) (y : ∀ k : ℕ, aux_sym_8728 D (G.aux_sym_10933 k)) {k : ℕ} (hk : k < G.n) :
    zmodDef_268 b (G.aux_sym_10933 k) (G.auxDef_8801 t y (G.n - k)) =
      y k + zmodDef_268 b (G.aux_sym_10933 k) (G.π k * G.auxDef_8801 t y (G.n - (k + 1))) := by
  rw [G.aux_lem_6391 t y hk, aux_eq_lem_2846, aux_eq_lem_9790, aux_eq_lem_2846]

private abbrev auxDef_13251 : Type :=
  ((k : Fin G.n) → aux_sym_8728 D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀)) × aux_sym_8728 D G.B₀ ×
    aux_sym_8728 D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') ×
      (Fin G.N → aux_sym_8728 D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') × aux_sym_8728 D G.B₀)

private def auxDef_4784 (ω : aux_sym_1797) : G.auxDef_13251 :=
  ((fun k : Fin G.n => G.X k ω), G.Z ω, G.R ω, fun j : Fin G.N => (G.aux_sym_491 j ω, G.aux_sym_1100 j ω))

private def auxDef_4540 (x : (k : Fin G.n) → aux_sym_8728 D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀)) :
    ∀ k : ℕ, aux_sym_8728 D (G.aux_sym_10933 k) :=
  fun k => if h : k < G.n then x ⟨k, h⟩ else 0

private def auxDef_5720 (t : G.auxDef_13251) : G.auxDef_13251 :=
  ((fun k : Fin G.n => zmodDef_268 b (G.aux_sym_10933 k) (G.auxDef_8801 0 (G.auxDef_4540 t.1) (G.n - k))), t.2.1, t.2.2.1, t.2.2.2)

private theorem aux_injective_lem_386 : Function.Injective G.auxDef_5720 := by
  rintro ⟨x, z, r, w⟩ ⟨x', z', r', w'⟩ h
  simp only [auxDef_5720, Prod.mk.injEq] at h
  obtain ⟨hx, rfl, rfl, rfl⟩ := h
  have key : ∀ k : Fin G.n,
      G.auxDef_8801 0 (G.auxDef_4540 x) (G.n - k) = G.auxDef_8801 0 (G.auxDef_4540 x') (G.n - k) := by
    intro k
    have e := congrFun hx k
    simp only [G.aux_lem_6391 0 _ k.2, aux_eq_lem_2846] at e ⊢
    rw [e]
  have aux_sym_4918 : ∀ k : Fin G.n,
      G.auxDef_8801 0 (G.auxDef_4540 x) (G.n - (k + 1)) = G.auxDef_8801 0 (G.auxDef_4540 x') (G.n - (k + 1)) := by
    intro k
    by_cases hk : (k : ℕ) + 1 < G.n
    · exact key ⟨k + 1, hk⟩
    · have h0 : G.n - (k + 1) = 0 := by omega
      rw [h0]
      rfl
  refine Prod.ext ?_ rfl
  funext k
  have e := congrFun hx k
  rw [G.aux_lem_33140 0 (G.auxDef_4540 x) k.2, G.aux_lem_33140 0 (G.auxDef_4540 x') k.2, aux_sym_4918 k] at e
  have e' := add_right_cancel e
  simpa [auxDef_4540, k.2] using e'

private theorem aux_eq_lem_14828 (T : aux_sym_1797 → 𝓞 L) {i : ℕ} (hi : i < G.n) (ω : aux_sym_1797) :
    G.small T i ω = aux_sym_1850 b (zmodDef_268 b (G.aux_sym_10933 i) (aux_sym_1850 b (G.X i ω) + G.π i * G.small T (i + 1) ω)) := by
  simp only [small, G.aux_eq_lem_7533]
  exact G.aux_lem_6391 (T ω) (fun k => G.X k ω) hi

private theorem aux_eq_lem_11802 (T : aux_sym_1797 → 𝓞 L) (ω : aux_sym_1797) : G.small T G.n ω = T ω := by
  show G.auxDef_10113 T (G.n - G.n) ω = T ω
  rw [Nat.sub_self]
  rfl

private theorem aux_le_lem_1779 (T : aux_sym_1797 → 𝓞 L) (ω : aux_sym_1797) : ∀ d k, G.n - k = d → k ≤ G.n →
    (∀ i, k ≤ i → i < G.n →
      G.small (fun _ => 0) i ω = aux_sym_1850 b (G.X i ω) + G.π i * G.small (fun _ => 0) (i + 1) ω ∧
      G.small T i ω =
        aux_sym_1850 b (G.X i ω) + G.π i * G.small T (i + 1) ω) →
    G.small (fun _ => 0) k ω + G.finsetDef_11 k * T ω = G.small T k ω := by
  intro d
  induction d with
  | zero =>
    intro k hd hk _
    have aux_sym_11025 : k = G.n := by omega
    subst aux_sym_11025
    rw [G.aux_eq_lem_11802, G.aux_eq_lem_11802]
    simp [finsetDef_11]
  | succ d ih =>
    intro k hd hk hno
    have aux_sym_11025 : k < G.n := by omega
    have h1 := ih (k + 1) (by omega) (by omega) (fun i hi1 aux_sym_3241 => hno i (by omega) aux_sym_3241)
    obtain ⟨hw0, h_step_25227⟩ := hno k le_rfl aux_sym_11025
    have hPi : G.finsetDef_11 k = G.π k * G.finsetDef_11 (k + 1) := Finset.prod_eq_prod_Ico_succ_bot aux_sym_11025 _
    rw [hw0, h_step_25227, ← h1, hPi]
    ring

private theorem aux_le_lem_9211 {A B : aux_sym_1797 → Prop} (h : ∀ ω, A ω → B ω) : aux_sym_297 A ≤ aux_sym_297 B := by
  unfold aux_sym_297
  exact MeasureTheory.measureReal_mono (fun ω hω => h ω hω)

private theorem sum_le_of_finset_lem_58 (s : Finset ℕ) (A : ℕ → aux_sym_1797 → Prop) :
    aux_sym_297 (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, aux_sym_297 (A i) := by
  unfold aux_sym_297
  have e : {ω | ∃ i ∈ s, A i ω} = ⋃ i ∈ s, {ω | A i ω} := by
    ext ω
    simp
  rw [e]
  exact MeasureTheory.measureReal_biUnion_finset_le s _

private theorem aux_le_lem_5847 (A B : aux_sym_1797 → Prop) : aux_sym_297 (fun ω => A ω ∨ B ω) ≤ aux_sym_297 A + aux_sym_297 B := by
  unfold aux_sym_297
  have e : {ω | A ω ∨ B ω} = {ω | A ω} ∪ {ω | B ω} := by
    ext ω
    simp
  rw [e]
  exact MeasureTheory.measureReal_union_le _ _

private theorem aux_le_lem_4397 (T : aux_sym_1797 → 𝓞 L)
    (hT : ∀ ω ω', G.R ω = G.R ω' → (∀ j < G.N, G.aux_sym_491 j ω = G.aux_sym_491 j ω') → T ω = T ω')
    (h_step_44532 : ∀ ω, finsetDef_86 b (T ω) < G.aux_sym_447) {i : ℕ} (hi : i < G.n) :
    aux_sym_297 (fun ω => G.small T i ω ≠ aux_sym_1850 b (G.X i ω) + G.π i * G.small T (i + 1) ω) ≤ 1 / (G.u : ℝ) := by
  classical
  let e := ((Equiv.piSplitAt (⟨i, hi⟩ : Fin G.n)
      (fun k : Fin G.n => aux_sym_8728 D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀))).prodCongr
      (Equiv.refl (aux_sym_8728 D G.B₀ × aux_sym_8728 D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') ×
        (Fin G.N → aux_sym_8728 D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') × aux_sym_8728 D G.B₀)))).trans
      (Equiv.prodAssoc _ _ _)
  have h_step_27866 : AuxNs2909 fun ω => e (G.auxDef_4784 ω) := aux_sym_1069.aux_lem_17925 G.aux_sym_4795 e
  obtain ⟨h_step_33693, -, hind⟩ :=
    (aux_sym_3104 (E := fun ω => (e (G.auxDef_4784 ω)).1) (E' := fun ω => (e (G.auxDef_4784 ω)).2)).mp h_step_27866
  have hF : auxDef_10189 (fun ω => G.π i * G.small T (i + 1) ω) (fun ω => (e (G.auxDef_4784 ω)).2) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun p => p.2.2.1) h
    have hR : G.R ω = G.R ω' := h2
    have h3 := congrArg (fun p => p.2.2.2) h
    have hC : ∀ j < G.N, G.aux_sym_491 j ω = G.aux_sym_491 j ω' := fun j hj => congrArg Prod.fst (congrFun h3 ⟨j, hj⟩)
    show G.π i * G.small T (i + 1) ω = G.π i * G.small T (i + 1) ω'
    congr 1
    simp only [small, G.aux_eq_lem_7533]
    rw [hT ω ω' hR hC]
    apply G.aux_eq_lem_1780 _ (by omega)
    intro m hm1 aux_sym_3668
    exact congrFun h1 ⟨⟨m, aux_sym_3668⟩, by
      intro hc
      have := congrArg Fin.val hc
      simp at this
      omega⟩
  have h_step_46029 : AuxNs2909 (G.X i) := h_step_33693
  have h_step_23585 : Indep (G.X i) (fun ω => G.π i * G.small T (i + 1) ω) := hind.mono (fun _ _ h => h) hF
  have aux_sym_398 : (fun ω => G.small T i ω ≠ aux_sym_1850 b (G.X i ω) + G.π i * G.small T (i + 1) ω) =
      fun ω => aux_sym_1850 b (auxDef_3892 b (G.X i ω) (G.π i * G.small T (i + 1) ω)) ≠
        aux_sym_1850 b (G.X i ω) + G.π i * G.small T (i + 1) ω := by
    funext ω
    rw [G.aux_eq_lem_14828 T hi ω, aux_eq_lem_9790, aux_eq_lem_2846]
    try rfl
  rw [aux_sym_398]
  have hu : (0 : ℝ) < (G.u : ℝ) := Nat.cast_pos.mpr (pow_pos G.q₀.2.pos _)
  have hN : (0 : ℝ) < (G.aux_sym_10933 i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have hc1 : 1 ≤ c := G.law.one_le
  have h_step_36264 : (Fintype.card D : ℝ) ≤ c := G.law.card_le
  have hc3 : 0 ≤ c ^ 3 := pow_nonneg (by linarith) 3
  have h_step_34512 : 0 ≤ G.aux_sym_2665 := by linarith [G.fld_2980]
  obtain ⟨K, hK0, hK, hKu⟩ : ∃ K : ℝ, 0 ≤ K ∧ (∀ ω, (finsetDef_86 b (G.small T (i + 1) ω) : ℝ) ≤ K) ∧
      c ^ 4 * G.aux_sym_2665 * K * (G.u : ℝ) ≤ (G.aux_sym_10933 i : ℝ) := by
    rcases Nat.lt_or_ge (i + 1) G.n with hlt | aux_sym_1561
    · refine ⟨(G.aux_sym_10933 (i + 1) : ℝ), by positivity, fun ω => ?_, ?_⟩
      · rw [G.aux_eq_lem_14828 T hlt ω]
        exact_mod_cast (aux_lt_lem_1163 b _).le
      · have h_step_35146 : (G.u : ℝ) * (G.u : ℝ) * (G.aux_sym_10933 (i + 1) : ℝ) = (G.aux_sym_10933 i : ℝ) := by
          obtain ⟨t, ht⟩ : ∃ t, G.n - i - 1 = t + 1 := ⟨G.n - i - 2, by omega⟩
          have ht' : G.n - (i + 1) - 1 = t := by omega
          simp only [aux_sym_10933, u]
          rw [ht, ht']
          push_cast
          ring
        have hle : c ^ 4 * G.aux_sym_2665 ≤ (G.u : ℝ) := G.le_u
        calc c ^ 4 * G.aux_sym_2665 * (G.aux_sym_10933 (i + 1) : ℝ) * (G.u : ℝ)
            = (c ^ 4 * G.aux_sym_2665) * ((G.u : ℝ) * (G.aux_sym_10933 (i + 1) : ℝ)) := by ring
          _ ≤ (G.u : ℝ) * ((G.u : ℝ) * (G.aux_sym_10933 (i + 1) : ℝ)) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
          _ = (G.aux_sym_10933 i : ℝ) := by rw [← h_step_35146]; ring
    · have aux_sym_7472 : i + 1 = G.n := by omega
      refine ⟨(G.aux_sym_447 : ℝ), by positivity, fun ω => ?_, ?_⟩
      · rw [aux_sym_7472, G.aux_eq_lem_11802]
        exact_mod_cast (h_step_44532 ω).le
      · have h_step_35146 : (G.aux_sym_10933 i : ℝ) = (G.u : ℝ) * (G.B₀ : ℝ) := by
          have h0 : G.n - i - 1 = 0     := by omega
          simp only [aux_sym_10933, u]
          rw [h0]
          push_cast
          ring
        have hle : c ^ 4 * G.aux_sym_2665 * (G.aux_sym_447 : ℝ) ≤ (G.B₀ : ℝ) := G.fld_2301
        rw [h_step_35146]
        calc c ^ 4 * G.aux_sym_2665 * (G.aux_sym_447 : ℝ) * (G.u : ℝ) = (G.u : ℝ) * (c ^ 4 * G.aux_sym_2665 * (G.aux_sym_447 : ℝ)) := by ring
          _ ≤ (G.u : ℝ) * (G.B₀ : ℝ)    := mul_le_mul_of_nonneg_left hle hu.le
  have hB : ∀ ω, finsetDef_86 b (G.π i * G.small T (i + 1) ω) ≤ ⌊c ^ 3 * G.aux_sym_2665 * K⌋₊ := by
    intro ω
    apply Nat.le_floor
    calc (finsetDef_86 b (G.π i * G.small T (i + 1) ω) : ℝ)
        ≤ c ^ 3 * NumberField.house ((G.π i : 𝓞 L) : L) * finsetDef_86 b (G.small T (i + 1) ω) :=
          G.law.number_field_le_lem_8 _ _
      _ ≤ c ^ 3 * G.aux_sym_2665 * K :=
          mul_le_mul (mul_le_mul_of_nonneg_left (G.aux_sym_7599 i) hc3) (hK ω) (Nat.cast_nonneg _)
            (mul_nonneg hc3 h_step_34512)
  refine (card_le_lem_85 b h_step_46029 h_step_23585 hB).trans ?_
  apply (div_le_div_iff₀ hN hu).mpr
  have hfl : (⌊c ^ 3 * G.aux_sym_2665 * K⌋₊ : ℝ) ≤ c ^ 3 * G.aux_sym_2665 * K := Nat.floor_le (mul_nonneg (mul_nonneg hc3 h_step_34512) hK0)
  calc (Fintype.card D : ℝ) * (⌊c ^ 3 * G.aux_sym_2665 * K⌋₊ : ℝ) * (G.u : ℝ)
      ≤ c * (c ^ 3 * G.aux_sym_2665 * K) * (G.u : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul h_step_36264 hfl (Nat.cast_nonneg _) (by linarith)) hu.le
    _ = c ^ 4 * G.aux_sym_2665 * K * (G.u : ℝ) := by ring
    _ ≤ (G.aux_sym_10933 i : ℝ) := hKu
    _ = 1 * (G.aux_sym_10933 i : ℝ) := by ring
private theorem aux_le_lem_8221 (aux_sym_9292 : aux_sym_1797 → aux_sym_8728 D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R'))
    (h_step_37551 : aux_sym_9292 = G.R ∨ ∃ j < G.N, aux_sym_9292 = G.aux_sym_491 j) : ∃ γ : auxDef_4947,
    (∀ k < G.n, aux_decl_574 γ (G.X k) = fun ω => zmodDef_268 b (G.aux_sym_10933 k) (G.small (fun _ => 0) k ω)) ∧
      ∀ k < G.n, aux_sym_297 (fun ω => aux_sym_1850 b (aux_decl_574 γ (fun ω => auxDef_3892 b (G.X k ω) (G.finsetDef_11 k * aux_sym_1850 b (aux_sym_9292 ω))) ω) ≠
        G.small (fun ω => aux_sym_1850 b (aux_sym_9292 ω)) k ω) ≤ 2 * G.n / (G.u : ℝ) := by
  classical
  let e : G.auxDef_13251 ≃ G.auxDef_13251 := Equiv.ofBijective G.auxDef_5720 G.aux_injective_lem_386.bijective_of_finite
  have hU : AuxNs2909 fun ω => e (G.auxDef_4784 ω) := aux_sym_1069.aux_lem_17925 G.aux_sym_4795 e
  obtain ⟨γ, hγ⟩ := conj' G.aux_sym_4795.1 hU.1 (aux_sym_1069.aux_lem_22646 G.aux_sym_4795 hU)
  have hc : ∀ ω, G.auxDef_4784 (γ.1.symm ω) = G.auxDef_5720 (G.auxDef_4784 ω) := fun ω => congrFun hγ ω
  have hX : ∀ k < G.n, aux_decl_574 γ (G.X k) = fun ω => zmodDef_268 b (G.aux_sym_10933 k) (G.small (fun _ => 0) k ω) := by
    intro k hk
    funext ω
    have h1 := congrArg (fun t : G.auxDef_13251 => t.1 ⟨k, hk⟩) (hc ω)
    change G.X k (γ.1.symm ω) = zmodDef_268 b (G.aux_sym_10933 k) (G.small (fun _ => 0) k ω)
    refine h1.trans ?_
    change zmodDef_268 b (G.aux_sym_10933 k) (G.auxDef_8801 0 (G.auxDef_4540 (fun k : Fin G.n => G.X k ω)) (G.n - k)) = _
    congr 1
    simp only [small, G.aux_eq_lem_7533]
    exact G.aux_eq_lem_1780 0 (by omega) (fun m _ aux_sym_3668 => by simp [auxDef_4540, aux_sym_3668])
  have hR : aux_decl_574 γ G.R = G.R := funext fun ω => congrArg (fun t : G.auxDef_13251 => t.2.2.1) (hc ω)
  have hcop : ∀ j < G.N, aux_decl_574 γ (G.aux_sym_491 j) = G.aux_sym_491 j ∧ aux_decl_574 γ (G.aux_sym_1100 j) = G.aux_sym_1100 j := fun j hj =>
    ⟨funext fun ω => congrArg (fun t : G.auxDef_13251 => (t.2.2.2 ⟨j, hj⟩).1) (hc ω),
      funext fun ω => congrArg (fun t : G.auxDef_13251 => (t.2.2.2 ⟨j, hj⟩).2) (hc ω)⟩
  have h_step_21695 : aux_decl_574 γ aux_sym_9292 = aux_sym_9292 := by
    rcases h_step_37551 with rfl | ⟨j, hj, rfl⟩
    · exact hR
    · exact (hcop j hj).1
  refine ⟨γ, hX, ?_⟩
  intro k hk
  have h_step_52168 : ∀ ω, (∀ i, k ≤ i → i < G.n →
      G.small (fun _ => 0) i ω = aux_sym_1850 b (G.X i ω) + G.π i * G.small (fun _ => 0) (i + 1) ω ∧
      G.small (fun ω => aux_sym_1850 b (aux_sym_9292 ω)) i ω =
        aux_sym_1850 b (G.X i ω) + G.π i * G.small (fun ω => aux_sym_1850 b (aux_sym_9292 ω)) (i + 1) ω) →
      aux_sym_1850 b (aux_decl_574 γ (fun ω => auxDef_3892 b (G.X k ω) (G.finsetDef_11 k * aux_sym_1850 b (aux_sym_9292 ω))) ω) =
        G.small (fun ω => aux_sym_1850 b (aux_sym_9292 ω)) k ω := by
    intro ω hno
    have h1 := G.aux_le_lem_1779 (fun ω => aux_sym_1850 b (aux_sym_9292 ω)) ω (G.n - k) k rfl hk.le hno
    have h_step_6856 : G.X k (γ.1.symm ω) = zmodDef_268 b (G.aux_sym_10933 k) (G.small (fun _ => 0) k ω) := congrFun (hX k hk) ω
    have h_step_54800 : aux_sym_9292 (γ.1.symm ω) = aux_sym_9292 ω := congrFun h_step_21695 ω
    change aux_sym_1850 b (auxDef_3892 b (G.X k (γ.1.symm ω)) (G.finsetDef_11 k * aux_sym_1850 b (aux_sym_9292 (γ.1.symm ω)))) = _
    rw [h_step_6856, h_step_54800, auxDef_3892, ← aux_eq_lem_9790, h1, G.aux_eq_lem_14828 _ hk ω, aux_eq_lem_2846]
  have hw0 : ∀ i < G.n, aux_sym_297 (fun ω => G.small (fun _ => 0) i ω ≠
      aux_sym_1850 b (G.X i ω) + G.π i * G.small (fun _ => 0) (i + 1) ω) ≤ 1 / (G.u : ℝ) := fun i hi =>
    G.aux_le_lem_4397 (fun _ => 0) (fun _ _ _ _ => rfl)
      (fun ω => by
        show finsetDef_86 b 0 < G.aux_sym_447
        rw [show finsetDef_86 b (0 : 𝓞 L) = 0 by simp [finsetDef_86]]
        exact Nat.pos_of_ne_zero (NeZero.ne _)) hi
  have h_step_30467 : ∀ ω ω', G.R ω = G.R ω' → (∀ j < G.N, G.aux_sym_491 j ω = G.aux_sym_491 j ω') →
      aux_sym_1850 b (aux_sym_9292 ω) = aux_sym_1850 b (aux_sym_9292 ω') := by
    intro ω ω' h hC
    rcases h_step_37551 with rfl | ⟨j, hj, rfl⟩
    · rw [h]
    · rw [hC j hj]
  have h_step_25227 : ∀ i < G.n, aux_sym_297 (fun ω => G.small (fun ω => aux_sym_1850 b (aux_sym_9292 ω)) i ω ≠
      aux_sym_1850 b (G.X i ω) + G.π i * G.small (fun ω => aux_sym_1850 b (aux_sym_9292 ω)) (i + 1) ω) ≤ 1 / (G.u : ℝ) :=
    fun i hi => G.aux_le_lem_4397 (fun ω => aux_sym_1850 b (aux_sym_9292 ω))
      h_step_30467
      (fun ω => aux_lt_lem_1163 b (aux_sym_9292 ω)) hi
  have hu : (0 : ℝ) < (G.u : ℝ) := Nat.cast_pos.mpr (pow_pos G.q₀.2.pos _)
  calc aux_sym_297 (fun ω => aux_sym_1850 b (aux_decl_574 γ (fun ω => auxDef_3892 b (G.X k ω) (G.finsetDef_11 k * aux_sym_1850 b (aux_sym_9292 ω))) ω) ≠
        G.small (fun ω => aux_sym_1850 b (aux_sym_9292 ω)) k ω)
      ≤ aux_sym_297 (fun ω => ∃ i ∈ Finset.Ico k G.n,
          (G.small (fun _ => 0) i ω ≠ aux_sym_1850 b (G.X i ω) + G.π i * G.small (fun _ => 0) (i + 1) ω ∨
          G.small (fun ω => aux_sym_1850 b (aux_sym_9292 ω)) i ω ≠
            aux_sym_1850 b (G.X i ω) + G.π i * G.small (fun ω => aux_sym_1850 b (aux_sym_9292 ω)) (i + 1) ω)) := by
        apply aux_le_lem_9211
        intro ω hω
        by_contra hno
        push Not at hno
        exact hω (h_step_52168 ω fun i h1 h2 => hno i (Finset.mem_Ico.mpr ⟨h1, h2⟩))
    _ ≤ ∑ i ∈ Finset.Ico k G.n, aux_sym_297 (fun ω =>
          G.small (fun _ => 0) i ω ≠ aux_sym_1850 b (G.X i ω) + G.π i * G.small (fun _ => 0) (i + 1) ω ∨
          G.small (fun ω => aux_sym_1850 b (aux_sym_9292 ω)) i ω ≠
            aux_sym_1850 b (G.X i ω) + G.π i * G.small (fun ω => aux_sym_1850 b (aux_sym_9292 ω)) (i + 1) ω) :=
        sum_le_of_finset_lem_58 _ _
    _ ≤ ∑ i ∈ Finset.Ico k G.n, 2 / (G.u : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := (Finset.mem_Ico.mp hi).2
        have h2 : 2 / (G.u : ℝ) = 1 / (G.u : ℝ) + 1 / (G.u : ℝ) := by ring
        rw [h2]
        exact (aux_le_lem_5847 _ _).trans (add_le_add (hw0 i hi') (h_step_25227 i hi'))
    _ ≤ 2 * G.n / (G.u : ℝ) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_div_assoc']
        apply div_le_div_of_nonneg_right _ hu.le
        have : ((G.n - k : ℕ) : ℝ) ≤ (G.n : ℝ) := by exact_mod_cast Nat.sub_le _ _
        linarith

end AuxNs6046
end aux_sym_9833.Field

open scoped NNReal BigOperators NumberField
namespace aux_sym_10207.AuxNs316.AuxNs4043
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_10207.AuxNs316

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem card_le_lem_422 (w : AuxNs1686 L) (G : AuxNs6046 (w.aux_decl_33 1) w.aux_sym_9065) (aux_sym_9292 : aux_sym_1797 → aux_sym_8728 w.D (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ)))
    (h_step_37551 : aux_sym_9292 = G.R ∨ ∃ j < G.N, aux_sym_9292 = G.aux_sym_491 j) : ∃ γ₀ : auxDef_4947,
    (∀ k < G.n, aux_decl_574 γ₀ (G.X k) = fun o => zmodDef_268 (w.aux_decl_33 1) (G.aux_sym_10933 k) (G.small (fun _ => 0) k o)) ∧
    ∀ k < G.n, aux_sym_297 (fun o => w.algHomDef_175 1 (aux_decl_574 γ₀ (w.auxDef_6287 1 (G.X k) fun o => G.finsetDef_11 k * w.algHomDef_175 1 aux_sym_9292 o)) o ≠
      G.small (w.algHomDef_175 1 aux_sym_9292) k o) ≤ 2 * (G.n : ℝ) * (Fintype.card w.D : ℝ) / (G.u : ℝ) := by
  obtain ⟨γ, hX, hpr⟩ := G.aux_le_lem_8221 aux_sym_9292 h_step_37551
  haveI : Nonempty w.D := (w.aux_decl_33 1).index_nonempty
  have hD : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast Fintype.card_pos
  have hu : (0 : ℝ) < (G.u : ℝ) := Nat.cast_pos.mpr (pow_pos G.q₀.2.pos _)
  refine ⟨γ, hX, fun k hk => (hpr k hk).trans ?_⟩
  apply div_le_div_of_nonneg_right _ hu.le
  have h2n : (0 : ℝ) ≤ 2 * (G.n : ℝ) := by positivity
  exact le_mul_of_one_le_right h2n hD

end aux_sym_10207.AuxNs316.AuxNs4043
