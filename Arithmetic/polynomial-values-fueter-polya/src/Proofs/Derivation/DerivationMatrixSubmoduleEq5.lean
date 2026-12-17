module
public import Proofs.Derivation.DerivationMvpolyMatrix27

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_6479.AuxNs5464.AuxNs192

variable {K : Type} [Field K] [CharZero K] {r : ℕ}

theorem aux_lem_4608 (v : Fin r → Derivation ℚ K K) {m : ℕ} (b : Fin r) (a : Fin m → Fin r) (y : K) :
    aux_sym_133 (v ∘ Fin.cons b a) y = v b (aux_sym_133 (v ∘ a) y) := by
  simp [aux_sym_133, List.ofFn_succ]

theorem eq_of_derivation_lem_111 (v : Fin r → Derivation ℚ K K) (a : Fin 0 → Fin r) (y : K) : aux_sym_133 (v ∘ a) y = y := by
  simp [aux_sym_133]

variable {τ : Type} [Fintype τ]

def derivationDef_71 (v : Fin r → Derivation ℚ K K) (x : τ → K) (p : Σ m, Fin m → Fin r) : τ → K :=
  fun l => aux_sym_133 (v ∘ p.2) (x l)

def auxDef_2958 (v : Fin r → Derivation ℚ K K) (x : τ → K) (c : τ → K) : Prop :=
  ∀ (m : ℕ) (a : Fin m → Fin r), ∑ l, c l * aux_sym_133 (v ∘ a) (x l) = 0

theorem of_derivation_lem_72 {v : Fin r → Derivation ℚ K K} {x c : τ → K} (hc : auxDef_2958 v x c) (k : K) :
    auxDef_2958 v x (k • c) := by
  intro m a
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hc m a, mul_zero]

theorem of_derivation_lem_50 {v : Fin r → Derivation ℚ K K} {x c : τ → K} (hc : auxDef_2958 v x c)
    (b : Fin r) : auxDef_2958 v x fun l => v b (c l) := by
  intro m a
  have h0 := congrArg (v b) (hc m a)
  have h1 := hc (m + 1) (Fin.cons b a)
  simp only [aux_lem_4608] at h1
  rw [map_sum, map_zero] at h0
  simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib] at h0
  rw [h1, zero_add] at h0
  rw [← h0]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

open Classical in
theorem finset_card_ne_zero_of_derivation_lem {v : Fin r → Derivation ℚ K K} {x : τ → K}
    (hx : derivationSumDef_11 v x) :
    ∀ (n : ℕ) (c : τ → K), (Finset.univ.filter fun l => c l ≠ 0).card = n → auxDef_2958 v x c → c = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro c hn hc
  by_contra aux_sym_8036
  obtain ⟨l₀, hl₀⟩ : ∃ l, c l ≠ 0 := Function.ne_iff.mp aux_sym_8036
  have hdl : ((c l₀)⁻¹ • c) l₀ = 1 := by simp [hl₀]
  have hda : auxDef_2958 v x ((c l₀)⁻¹ • c) := of_derivation_lem_72 hc _
  have hconst : ∀ l b, v b (((c l₀)⁻¹ • c) l) = 0 := by
    intro l b
    have hlt : (Finset.univ.filter fun l => v b (((c l₀)⁻¹ • c) l) ≠ 0).card < n := by
      rw [← hn]
      apply Finset.card_lt_card
      refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨l₀, ?_, ?_⟩
      · intro l hl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        intro h
        apply hl
        simp [h]
      · simp [hl₀]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
        rw [hdl]
        exact Derivation.map_one_eq_zero _
    exact congrFun (ih _ hlt (fun l => v b (((c l₀)⁻¹ • c) l)) rfl (of_derivation_lem_50 hda b)) l
  have hsum : ∑ l, ((c l₀)⁻¹ • c) l * x l = 0 := by
    simpa [eq_of_derivation_lem_111] using hda 0 Fin.elim0
  have h0 := congrFun (hx _ hconst hsum) l₀
  rw [hdl] at h0
  exact one_ne_zero h0

theorem submodule_eq_of_derivation_lem {v : Fin r → Derivation ℚ K K} {x : τ → K}
    (hx : derivationSumDef_11 v x) : Submodule.span K (Set.range (derivationDef_71 v x)) = ⊤ := by
  classical
  by_contra aux_sym_8036
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr aux_sym_8036)
  have hfc : ∀ y : τ → K, f y = ∑ l, (f fun j => if l = j then 1 else 0) * y l := by
    intro y
    rw [LinearMap.pi_apply_eq_sum_univ f y]
    exact Finset.sum_congr rfl fun l _ => by rw [smul_eq_mul, mul_comm]
  have hc : auxDef_2958 v x fun l => f fun j => if l = j then 1 else 0 := by
    intro m a
    have h := hle (Submodule.subset_span ⟨⟨m, a⟩, rfl⟩)
    rw [LinearMap.mem_ker, hfc] at h
    simpa [derivationDef_71] using h
  have h0 := finset_card_ne_zero_of_derivation_lem hx _ _ rfl hc
  have h_step_51736 : ∀ l, (f fun j => if l = j then 1 else 0) = 0 := fun l => congrFun h0 l
  exact hf (LinearMap.ext fun y => by rw [hfc y]; simp [h_step_51736])

end aux_sym_5167.V.aux_sym_6479.AuxNs5464.AuxNs192

namespace aux_sym_5167.V.aux_sym_6479.AuxNs5464

open AuxNs192 in
theorem aux_decl_280 : AuxNs192 := by
  intro K _ _ r τ _ _ v x hx
  obtain ⟨s, hs, h_step_26873, hli⟩ := exists_linearIndependent K (Set.range (derivationDef_71 v x))
  have htop : ⊤ ≤ Submodule.span K (Set.range ((↑) : s → τ → K)) := by
    rw [Subtype.range_coe, h_step_26873, submodule_eq_of_derivation_lem hx]
  let e : τ ≃ s := (Pi.basisFun K τ).indexEquiv (Module.Basis.mk hli htop)
  have hmem : ∀ b, ∃ p, derivationDef_71 v x p = (e b : τ → K) := fun b => hs (e b).2
  choose p hp using hmem
  refine ⟨fun b => (p b).1, fun b => (p b).2, ?_⟩
  have hM : (Matrix.of fun b l => aux_sym_133 (v ∘ (p b).2) (x l)) = Matrix.of fun b => (e b : τ → K) := by
    ext b l
    exact congrFun (hp b) l
  rw [hM, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_rows_iff_isUnit]
  exact hli.comp e e.injective

end aux_sym_5167.V.aux_sym_6479.AuxNs5464
