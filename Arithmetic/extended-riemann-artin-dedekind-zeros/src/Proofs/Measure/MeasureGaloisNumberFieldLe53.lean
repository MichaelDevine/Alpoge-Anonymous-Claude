module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs2
public import Proofs.Galois.GaloisNumberFieldAlgHom19
public import Proofs.Galois.GaloisNumberFieldAlgHomLe37
public import Proofs.Measure.MeasurableMeasureGalois6
public import Proofs.NumberField.NumberFieldZmodFinsetEq2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3401
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs316

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_857 {A B : aux_sym_1797 → Prop} (h : ∀ ω, A ω → B ω) : aux_sym_297 A ≤ aux_sym_297 B := by
  unfold aux_sym_297
  exact measureReal_mono (fun ω hω => h ω hω) (measure_ne_top _ _)

theorem aux_eq_lem_2318 {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) {q : ℕ} (x : aux_sym_8728 D q)
    (j : D) : b.repr (aux_sym_1850 b x) j = ((x j).val : ℤ) := by
  rw [aux_sym_9833.Field.aux_sym_1850, map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem aux_eq_lem_4424 {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) {q : ℕ} [NeZero q]
    {t : 𝓞 L} (h : ∀ j, 0 ≤ b.repr t j ∧ b.repr t j < q) : aux_sym_1850 b (zmodDef_268 b q t) = t := by
  apply b.repr.injective
  ext j
  rw [aux_eq_lem_2318 b]
  simp only [zmodDef_268]
  rw [ZMod.val_intCast, Int.emod_eq_of_lt (h j).1 (h j).2]

theorem aux_eq_lem_7063 {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) {Q M' : ℕ} [NeZero Q]
    [NeZero M'] [NeZero (Q * M')] (x : aux_sym_8728 D Q) (y : aux_sym_8728 D M') :
    aux_sym_1850 b (zmodDef_268 b (Q * M') (aux_sym_1850 b x + (Q : 𝓞 L) * aux_sym_1850 b y)) = aux_sym_1850 b x + (Q : 𝓞 L) * aux_sym_1850 b y := by
  apply aux_eq_lem_4424 b
  intro j
  have hQ : (Q : 𝓞 L) * aux_sym_1850 b y = (Q : ℤ) • aux_sym_1850 b y := by rw [zsmul_eq_mul]; push_cast; rfl
  rw [hQ, map_add, map_zsmul, Finsupp.add_apply, Finsupp.smul_apply, aux_eq_lem_2318 b, aux_eq_lem_2318 b, smul_eq_mul]
  have hx : (x j).val < Q := ZMod.val_lt _
  have hy : (y j).val < M' := ZMod.val_lt _
  have hx' : ((x j).val : ℤ) < Q := by exact_mod_cast hx
  have hy' : ((y j).val : ℤ) + 1 ≤ M' := by exact_mod_cast hy
  refine ⟨by positivity, ?_⟩
  push_cast
  nlinarith [(Nat.cast_nonneg Q : (0 : ℤ) ≤ Q)]

theorem le_of_card_lem_25 (E : AuxNs3964 L) (r : ℕ) (G : AuxNs6046 (E.w.aux_decl_33 1) E.w.aux_sym_9065) (hq : (G.q₀ : ℕ) = E.P)
    (hn : G.n = r) (hN : G.N = 2) (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (hM : G.M 0 = E.top) (hr : 1 ≤ r)
    (h_step_32667 : r ≤ ⌈E.Z ^ 5⌉₊) (hu : 2 * (G.n : ℝ) * Fintype.card E.w.D / G.u ≤ E.sc.τ / 4) :
    ∃ (g : Fin 2 → auxDef_4947) (Ê : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ r)) (H : Fin 2 → aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)),
      (∀ j : Fin 2, ∀ k < G.n,
        aux_decl_574 (g j) (G.X k) = E.w.auxDef_6287 1 (G.X k) fun o => G.finsetDef_11 k * E.w.algHomDef_175 1 (G.aux_sym_491 j.1) o) ∧
      AuxNs2909 (fun ω => (Ê ω, H 0 ω, H 1 ω, fun k : {k : Fin G.n // 1 ≤ k.1} => G.X k.1 ω)) ∧
      ∀ j : Fin 2, aux_sym_297 (fun ω => E.w.algHomDef_175 1 (aux_decl_574 (g j) fun ω => zmodDef_268 (E.w.aux_decl_33 1) (G.M 0) (G.aux_sym_7269 0 ω)) ω ≠
        E.w.algHomDef_175 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.algHomDef_175 1 (H j) ω) ≤ E.sc.τ / 4 := by
  have key : ∀ (Q : ℕ) [NeZero Q], (G.q₀ : ℕ) ^ G.n = Q → G.M 0 = Q * E.auxDef_6353 r →
      ∃ (g : Fin 2 → auxDef_4947) (Ê : aux_sym_1797 → aux_sym_8728 E.w.D Q) (H : Fin 2 → aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)),
        (∀ j : Fin 2, ∀ k < G.n,
          aux_decl_574 (g j) (G.X k) = E.w.auxDef_6287 1 (G.X k) fun o => G.finsetDef_11 k * E.w.algHomDef_175 1 (G.aux_sym_491 j.1) o) ∧
        AuxNs2909 (fun ω => (Ê ω, H 0 ω, H 1 ω, fun k : {k : Fin G.n // 1 ≤ k.1} => G.X k.1 ω)) ∧
        ∀ j : Fin 2, aux_sym_297 (fun ω => E.w.algHomDef_175 1 (aux_decl_574 (g j) fun ω => zmodDef_268 (E.w.aux_decl_33 1) (G.M 0) (G.aux_sym_7269 0 ω)) ω ≠
          E.w.algHomDef_175 1 Ê ω + ((Q : ℕ) : 𝓞 L) * E.w.algHomDef_175 1 (H j) ω) ≤ E.sc.τ / 4 := by
    intro Q _ hQ h_step_4686
    subst hQ
    obtain ⟨g, Ê, H, h_step_27897, hunif, h_step_11269⟩ :=
      NumberFieldZmodNs.aux_lem_20165 G hπ hN (by omega) (E.auxDef_6353 r) h_step_4686
    refine ⟨fun j => g j.1, Ê, H, fun j k hk => (h_step_27897 j.1 (by rw [hN]; exact j.2)).1 k hk, hunif, fun j => ?_⟩
    refine le_trans (aux_le_lem_857 fun ω hA => ?_) ((h_step_11269 j).trans hu)
    intro hB
    apply hA
    haveI : NeZero ((G.q₀ : ℕ) ^ G.n * E.auxDef_6353 r) := ⟨by rw [← h_step_4686]; exact NeZero.ne _⟩
    show aux_sym_1850 (E.w.aux_decl_33 1) (aux_decl_574 (g j.1) (fun ω => zmodDef_268 (E.w.aux_decl_33 1) (G.M 0) (G.aux_sym_7269 0 ω)) ω) = _
    rw [hB, h_step_4686]
    have h := aux_eq_lem_7063 (E.w.aux_decl_33 1) (Ê ω) (H j ω)
    push_cast at h ⊢
    exact h
  have hM' : G.M 0 = E.P ^ r * E.auxDef_6353 r := by
    rw [hM]
    unfold AuxNs3964.top AuxNs3964.auxDef_6353
    rw [← pow_add]
    congr 1
    omega
  exact key (E.P ^ r) (by rw [hq, hn]) hM'

theorem aux_le_lem_598 : ∀ c : ℕ, ∃ c' : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c' →
    ∀ (m r : ℕ) (F : ℕ → AuxNs3964.AuxNs2220 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r →
      (r : ℝ) ≤ E.Z ^ 3 → E.AuxNs232 m r F → Nonempty (AuxNs1752.AlgHomStruct3 E m r F c) := by
  intro c
  obtain ⟨c', hc'⟩ := alg_hom_le_lem_9 (L := L) c
  refine ⟨c', fun E hE m r F hm1 h_step_38147 hmn hr1 h_step_25315 hF => ?_⟩
  obtain ⟨aux_sym_5829, aux_sym_9320⟩ := alg_hom_le_lem_46 E hF
  obtain ⟨G, hq, hn, hN, hπ, hM, h_step_34073, hadm⟩ := hc' E hE m r aux_sym_5829 hm1 h_step_38147 hmn hr1 h_step_25315
  obtain ⟨C, hC⟩ := aux_sym_9320 G.n (((G.q₀ : ℕ) : ℝ) * (1 - 1 / E.sc.T)) hn (by rw [hq])
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_32667 : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have h1 : (r : ℝ) ≤ E.Z ^ 5 := h_step_25315.trans (pow_le_pow_right₀ aux_sym_1266 (by norm_num))
    exact_mod_cast h1.trans (Nat.le_ceil _)
  have hu : 2 * (G.n : ℝ) * Fintype.card E.w.D / G.u ≤ E.sc.τ / 4 := by
    have h_step_21241 := h_step_34073.fld_1346
    have hu0 : (0 : ℝ) < G.u := by exact_mod_cast pow_pos G.q₀.2.pos _
    have hd : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    rw [div_le_iff₀ hu0] at h_step_21241 ⊢
    change 8 * ((G.n : ℝ) + 1) * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * G.u at h_step_21241
    nlinarith
  obtain ⟨g, Ê, H, h_step_27897, hunif, h_step_43093⟩ := le_of_card_lem_25 E r G hq hn hN hπ hM hr1 h_step_32667 hu
  have h_step_6903 : ∀ i ≤ G.n, AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m (C.aux_sym_8338 i) := by
    intro i hi
    rw [hC i hi]
    have hFi : E.AuxNs232 m i F :=
      ⟨hF.1, fun i' hi' => hF.2.1 i' (by omega), fun i' hi' => hF.2.2 i' (by omega)⟩
    exact ⟨hm1, hmn, E.g, E.aux_sym_7415, E.fld_2971, AuxNs1137.aux_lem_30752 E ⟨F, hFi, rfl⟩⟩
  exact ⟨⟨aux_sym_5829, G, C, hq, hn, hN, hπ, hM, hC, h_step_34073, h_step_6903, hadm, g, h_step_27897, Ê, H, hunif, h_step_43093⟩⟩

end aux_sym_10207.AuxNs3401

namespace aux_sym_10207.AuxNs1752

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_598 : ∀ c : ℕ, ∃ c' : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c' →
    ∀ (m r : ℕ) (F : ℕ → AuxNs3964.AuxNs2220 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r →
      (r : ℝ) ≤ E.Z ^ 3 → E.AuxNs232 m r F → Nonempty (AlgHomStruct3 E m r F c) :=
  aux_sym_10207.AuxNs3401.aux_le_lem_598

end aux_sym_10207.AuxNs1752

end
