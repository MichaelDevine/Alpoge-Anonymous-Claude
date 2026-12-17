module
public import Proofs.NumberField.NumberFieldFinsetSumDefs
public import Proofs.NumberField.NumberFieldZmodFinsetEq
public import Proofs.NumberField.NumberFieldLt
public import Proofs.NumberField.NumberFieldFinsetCardLe2
public import Proofs.NumberField.NumberFieldSubmoduleIdealLe3
public import Proofs.NumberField.NumberFieldIdealFinsetEq
public import Proofs.NumberField.NumberFieldFinset7
public import Proofs.Finset.FinsetCardSumLe25
public import Proofs.ZMod.ZmodFinsetCardLe6
public import Proofs.NumberField.NumberFieldFinrankLinearMapEq3

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_4249.aux_sym_1256

namespace AuxNs1072

theorem sum_le_lem_174 {ι : Type} (s : Finset ι) (A : ι → aux_sym_1797 → Prop) :
    aux_sym_297 (fun ω => ∃ k ∈ s, A k ω) ≤ ∑ k ∈ s, aux_sym_297 (A k) := by
  unfold aux_sym_297
  have h : {ω | ∃ k ∈ s, A k ω} = ⋃ k ∈ s, {ω | A k ω} := by
    ext ω
    simp
  rw [h]
  exact MeasureTheory.measureReal_biUnion_finset_le _ _

theorem aux_lem_16242 {Γ Δ : Type} {V : aux_sym_1797 → Γ} (hV : Loc V) (f : Γ → Δ) : Loc fun ω => f (V ω) := by
  obtain ⟨I, hI⟩ := hV
  exact ⟨I, fun x y h => congrArg f (hI h)⟩

end AuxNs1072

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace AuxNs6046
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : AuxNs6046 b c)

theorem aux_lem_8330 {N₀ : ℕ} [NeZero N₀] (hN₀ : Nat.Coprime N₀ G.q₀) {A : ℝ} (hA : 0 ≤ A)
    (hnorm : (Ideal.absNorm (Ideal.span {G.aux_sym_246, (G.S : 𝓞 L)}) : ℝ) ≤ A ^ Fintype.card D) :
    ∃ (g : ℕ → auxDef_4947) (Y : ℕ → aux_sym_1797 → aux_sym_8728 D N₀),
      (∀ j < G.N, (∀ k < G.n, aux_decl_574 (g j) (G.X k) = fun ω => auxDef_3892 b (G.X k ω) (G.finsetDef_11 k * aux_sym_1850 b (G.aux_sym_491 j ω))) ∧
        aux_decl_574 (g j) G.Z = G.aux_sym_1100 j) ∧
      AuxNs2909 (fun ω (j : Fin G.N) => Y j ω) ∧
      ∀ j < G.N, aux_sym_297 (fun ω => aux_decl_574 (g j) (fun ω => zmodDef_268 b N₀ (G.aux_sym_7269 0 ω)) ω ≠ Y j ω) ≤
        (G.n : ℝ) / G.u + G.N * c ^ 2 * A * N₀ / G.M 0 := by
  have hg : ∀ j : ℕ, ∃ g : auxDef_4947, j < G.N →
      (∀ k < G.n, aux_decl_574 g (G.X k) = fun ω => auxDef_3892 b (G.X k ω) (G.finsetDef_11 k * aux_sym_1850 b (G.aux_sym_491 j ω))) ∧
        aux_decl_574 g G.Z = G.aux_sym_1100 j := by
    intro j
    by_cases hj : j < G.N
    · obtain ⟨g, hg⟩ := AuxNs1072.aux_lem_3381 G hj
      exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun h => absurd h hj⟩
  choose g hg using hg
  obtain ⟨rep, hrep⟩ := AuxNs1072.ideal_le_of_coprime_card_lem G hN₀ hA hnorm
  have hc1 : (1 : ℝ) ≤ c := G.law.one_le
  have h_step_54585 : (0 : ℝ) ≤ c * A * N₀ := by positivity
  set B : ℕ := ⌊c * A * N₀⌋₊ with h_step_18648
  have h_step_38623 : ∀ r, finsetDef_86 b (rep r) ≤ B := fun r => Nat.le_floor (hrep r).2.2
  set T : aux_sym_1797 → (Fin G.N → aux_sym_8728 D (G.M 0)) := fun ω j => AuxNs1072.top G j ω with hT
  have hloc : Loc T := by
    choose I hI using fun j : Fin G.N => (AuxNs1072.aux_lem_14856 G j.2).1
    refine ⟨Finset.univ.biUnion I, fun x y h => funext fun j => hI j fun i hi => h i ?_⟩
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_coe.1 hi⟩)
  set κ : (Fin G.N → aux_sym_8728 D (G.M 0)) → (Fin G.N → aux_sym_8728 D N₀) := fun a j => zmodDef_268 b N₀ (aux_sym_1850 b (a j)) with hκ
  set τ : ℝ := G.N * (Fintype.card D * B / G.M 0) with h_step_20118
  set t : (Fin G.N → aux_sym_8728 D N₀) → (Fin G.N → aux_sym_8728 D (G.M 0)) := fun i j => zmodDef_268 b (G.M 0) (rep (i j)) with h_step_40009
  have h_step_3873 : ∀ (j : Fin G.N) (x : 𝓞 L), finsetDef_86 b x ≤ B →
      aux_sym_297 (fun ω => aux_sym_1850 b (auxDef_3892 b (AuxNs1072.top G j ω) x) ≠ aux_sym_1850 b (AuxNs1072.top G j ω) + x) ≤
        Fintype.card D * B / G.M 0 := by
    intro j x hx
    have hU := AuxNs1072.aux_lem_14856 G j.2
    have hi : Indep (AuxNs1072.top G j) (fun _ : aux_sym_1797 => x) :=
      (AuxNs325.aux_lem_29309 hU.1).mono (fun _ _ h => h) (fun _ _ _ => rfl)
    exact card_le_lem_85 b hU hi (fun _ => hx)
  have hinv : ∀ (i : Fin G.N → aux_sym_8728 D N₀) (S : Set ((Fin G.N → aux_sym_8728 D (G.M 0)) × Unit)),
      aux_sym_297 (fun ω => (T ω, ()) ∈ S) = aux_sym_297 (fun ω => (((T ω, ()) : _ × Unit).1 + t i, ((T ω, ()) : _ × Unit).2) ∈ S) :=
    fun i S => AuxNs1072.mem_of_ideal_lem_48 G (t := fun j => rep (i j)) (fun j => (hrep _).1) {a | (a, ()) ∈ S}
  have h_step_35259 : ∀ i : Fin G.N → aux_sym_8728 D N₀,
      aux_sym_297 (fun ω => κ (((T ω, ()) : _ × Unit).1 + t i) ≠ κ ((T ω, ()) : _ × Unit).1 + (Equiv.refl _) i) ≤ τ := by
    intro i
    have h1 : aux_sym_297 (fun ω => κ (((T ω, ()) : _ × Unit).1 + t i) ≠ κ ((T ω, ()) : _ × Unit).1 + (Equiv.refl _) i) ≤
        aux_sym_297 (fun ω => ∃ j ∈ (Finset.univ : Finset (Fin G.N)),
          aux_sym_1850 b (auxDef_3892 b (AuxNs1072.top G j ω) (rep (i j))) ≠ aux_sym_1850 b (AuxNs1072.top G j ω) + rep (i j)) := by
      refine AuxNs325.aux_le_lem_3747 fun ω aux_sym_8036 => ?_
      by_contra hno
      push_neg at hno
      apply aux_sym_8036
      funext j
      show zmodDef_268 b N₀ (aux_sym_1850 b (auxDef_3892 b (AuxNs1072.top G j ω) (rep (i j)))) =
        zmodDef_268 b N₀ (aux_sym_1850 b (AuxNs1072.top G j ω)) + i j
      rw [hno j (Finset.mem_univ _), aux_eq_lem_9790, (hrep _).2.1]
    refine h1.trans ((AuxNs1072.sum_le_lem_174 _ _).trans ?_)
    calc ∑ j ∈ (Finset.univ : Finset (Fin G.N)), aux_sym_297 (fun ω =>
          aux_sym_1850 b (auxDef_3892 b (AuxNs1072.top G j ω) (rep (i j))) ≠ aux_sym_1850 b (AuxNs1072.top G j ω) + rep (i j))
        ≤ ∑ _j ∈ (Finset.univ : Finset (Fin G.N)), (Fintype.card D * B / G.M 0 : ℝ) :=
          Finset.sum_le_sum fun j _ => h_step_3873 j _ (h_step_38623 _)
      _ = τ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hτ : (∑ i, aux_sym_297 (fun ω => κ (((T ω, ()) : _ × Unit).1 + t i) ≠
      κ ((T ω, ()) : _ × Unit).1 + (Equiv.refl _) i)) / Fintype.card (Fin G.N → aux_sym_8728 D N₀) ≤ τ := by
    have hpos : (0 : ℝ) < Fintype.card (Fin G.N → aux_sym_8728 D N₀) := by exact_mod_cast Fintype.card_pos
    rw [div_le_iff₀ hpos]
    calc (∑ i, aux_sym_297 (fun ω => κ (((T ω, ()) : _ × Unit).1 + t i) ≠
          κ ((T ω, ()) : _ × Unit).1 + (Equiv.refl _) i))
        ≤ ∑ _i : Fin G.N → aux_sym_8728 D N₀, τ := Finset.sum_le_sum fun i _ => h_step_35259 i
      _ = τ * Fintype.card (Fin G.N → aux_sym_8728 D N₀) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have aux_sym_4595 := card_sum_le_lem_77 (fun ω => (T ω, ())) (AuxNs1072.aux_lem_16242 hloc fun a => (a, ())) t hinv κ
    (Equiv.refl _) hτ
  obtain ⟨E, hE, -, h_step_41553⟩ := AuxNs325.aux_lem_21860 (Z := fun _ : aux_sym_1797 => ()) (V := fun ω => κ (T ω))
    (AuxNs325.aux_lem_10750 ()) (AuxNs1072.aux_lem_16242 hloc κ) (τ := τ) (by
      intro S
      have h := le_trans (le_abs_self _) (aux_sym_4595 {p | (p.2, p.1) ∈ S})
      rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
      have e1 : aux_sym_297 (fun ω => ((), κ (T ω)) ∈ S) =
          aux_sym_297 (fun ω => (κ ((T ω, ()) : _ × Unit).1, ((T ω, ()) : _ × Unit).2) ∈ {p | (p.2, p.1) ∈ S}) := rfl
      have e2 : (∑ x : Fin G.N → aux_sym_8728 D N₀, aux_sym_297 (fun ω => ((), x) ∈ S)) =
          ∑ x : Fin G.N → aux_sym_8728 D N₀, aux_sym_297 (fun ω => (x, ((T ω, ()) : _ × Unit).2) ∈ {p | (p.2, p.1) ∈ S}) := rfl
      rw [e1, e2]
      linarith)
  refine ⟨g, fun j ω => if h : j < G.N then E ω ⟨j, h⟩ else 0, fun j hj => hg j hj, ?_, ?_⟩
  · convert hE using 1
    funext ω j
    simp only [dif_pos j.2]
  · intro j hj
    have hbound : aux_sym_297 (fun ω => aux_decl_574 (g j) (fun ω => zmodDef_268 b N₀ (G.aux_sym_7269 0 ω)) ω ≠
        (if h : j < G.N then E ω ⟨j, h⟩ else 0)) ≤
        aux_sym_297 (fun ω => ∃ k ∈ Finset.range G.n, aux_sym_1850 b (auxDef_3892 b (G.X k ω) (G.finsetDef_11 k * aux_sym_1850 b (G.aux_sym_491 j ω))) ≠
          aux_sym_1850 b (G.X k ω) + G.finsetDef_11 k * aux_sym_1850 b (G.aux_sym_491 j ω)) + aux_sym_297 (fun ω => E ω ≠ κ (T ω)) := by
      refine AuxNs325.aux_le_lem_2945 fun ω hW hC => ?_
      push_neg at hW hC
      rw [dif_pos hj, hC]
      have hX : ∀ k ∈ Finset.range G.n, (G.s : 𝓞 L) ^ k * aux_sym_1850 b (G.X k ((g j).1.symm ω)) =
          (G.s : 𝓞 L) ^ k * aux_sym_1850 b (G.X k ω) + (G.s : 𝓞 L) ^ k * G.finsetDef_11 k * aux_sym_1850 b (G.aux_sym_491 j ω) := by
        intro k hk
        have h1 : G.X k ((g j).1.symm ω) = auxDef_3892 b (G.X k ω) (G.finsetDef_11 k * aux_sym_1850 b (G.aux_sym_491 j ω)) :=
          congrFun ((hg j hj).1 k (Finset.mem_range.1 hk)) ω
        rw [h1, hW k hk]
        ring
      have aux_sym_5944 : G.Z ((g j).1.symm ω) = G.aux_sym_1100 j ω := congrFun (hg j hj).2 ω
      have hsum : AuxNs1072.lam G ((g j).1.symm ω) + (G.S : 𝓞 L) * aux_sym_1850 b (G.Z ((g j).1.symm ω)) =
          AuxNs1072.lam G ω + G.aux_sym_246 * aux_sym_1850 b (G.aux_sym_491 j ω) + (G.S : 𝓞 L) * aux_sym_1850 b (G.aux_sym_1100 j ω) := by
        unfold AuxNs1072.lam
        rw [Finset.sum_congr rfl hX, Finset.sum_add_distrib, aux_sym_5944]
        unfold AuxNs6046.aux_sym_246
        rw [Finset.sum_mul]
      rw [not_ne_iff]
      show zmodDef_268 b N₀ (G.aux_sym_7269 0 ((g j).1.symm ω)) = zmodDef_268 b N₀ (aux_sym_1850 b (AuxNs1072.top G j ω))
      rw [AuxNs1072.aux_eq_lem_6853 G, hsum]
      rfl
    refine hbound.trans (add_le_add ?_ ?_)
    · refine (AuxNs1072.sum_le_lem_174 _ _).trans ?_
      calc ∑ k ∈ Finset.range G.n, aux_sym_297 (fun ω => aux_sym_1850 b (auxDef_3892 b (G.X k ω) (G.finsetDef_11 k * aux_sym_1850 b (G.aux_sym_491 j ω))) ≠
            aux_sym_1850 b (G.X k ω) + G.finsetDef_11 k * aux_sym_1850 b (G.aux_sym_491 j ω))
          ≤ ∑ _k ∈ Finset.range G.n, 1 / (G.u : ℝ) :=
            Finset.sum_le_sum fun k hk => AuxNs1072.aux_le_lem_10660 G hj (Finset.mem_range.1 hk)
        _ = (G.n : ℝ) / G.u := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    · refine h_step_41553.trans ?_
      have hM : (0 : ℝ) < (G.M 0 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (G.M 0))
      have hd : (Fintype.card D : ℝ) ≤ c := G.law.card_le
      have hB : (B : ℝ) ≤ c * A * N₀ := Nat.floor_le h_step_54585
      have h_step_33835 : (Fintype.card D : ℝ) * B ≤ c ^ 2 * A * N₀ := by
        calc (Fintype.card D : ℝ) * B ≤ c * (c * A * N₀) :=
              mul_le_mul hd hB (Nat.cast_nonneg _) (by linarith)
          _ = c ^ 2 * A * N₀ := by ring
      calc τ = G.N * ((Fintype.card D : ℝ) * B) / G.M 0 := by rw [h_step_20118]; ring
        _ ≤ G.N * (c ^ 2 * A * N₀) / G.M 0 := by gcongr
        _ = G.N * c ^ 2 * A * N₀ / G.M 0 := by ring

end AuxNs6046
end aux_sym_9833.Field
