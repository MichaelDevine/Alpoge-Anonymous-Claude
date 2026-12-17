module
public import Proofs.MvPolynomial.MvpolyDetDerivLe
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly94

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs5494.Dual
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs416
  aux_sym_5167.AuxNs890 aux_sym_5167.aux_sym_6159
open aux_sym_5167.AuxNs890.aux_sym_7242 (aux_sym_1085 derivation_ne_zero_lem_3 of_derivation_lem_147 aux_sym_10705)

theorem aux_lem_27403 (hS : aux_sym_6159.AuxNs6858) {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hP : auxDef_4018 g P T) : auxDef_11380 (g + 1) P T := by
  have hinj : Function.Injective T := fun i j h => hP.2.1.injective (congrArg P.x h)
  have hn : P.n ≤ P.M + 1 := by simpa using Fintype.card_le_of_injective T hinj
  have hM : P.M + 1 ≤ g + 1 := by have := hP.1; omega
  refine ⟨(hS P.K P.n (P.x ∘ T)).1 (g + 1) ⟨hP.2.1, by omega, P.M + 1, hM, P.x,
    fun b => aux_sym_10705 (Nat.le_succ g) (hP.2.2.1 b), P.intermediate_field_fld_3⟩, by omega, hM⟩

theorem of_derivation_lem_86 {m k : ℕ} {P : Pair} {b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K)}
    {δ f : P.K} (h_step_4656 : ∀ u : Fin P.n → P.K, P.aux_sym_10671 u = (aux_sym_1085 P b).aux_sym_10671 u * δ)
    (h : aevalDef_11 P m k f) : aevalDef_11 (aux_sym_1085 P b) m k (f / δ ^ m) := by
  intro O c hO hc
  obtain ⟨u, hu, hmem, hunit⟩ := h O c hO hc
  have aux_sym_5952 := h_step_4656 u
  refine ⟨u, fun h0 => hu (by rw [aux_sym_5952]; exact mul_eq_zero_of_left h0 δ), ?_, hunit⟩
  change f / δ ^ m / (P.x c ^ k * (aux_sym_1085 P b).aux_sym_10671 u ^ m) ∈ O
  have e : f / δ ^ m / (P.x c ^ k * (aux_sym_1085 P b).aux_sym_10671 u ^ m) = f / (P.x c ^ k * P.aux_sym_10671 u ^ m) := by
    rw [aux_sym_5952]
    ring
  rw [e]
  exact hmem

theorem aux_sym_3478 (hS : aux_sym_6159.AuxNs6858) {s : ℕ → ℕ} {N : ℕ → ℕ+} {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℝ → ℝ}
    (h_step_15831 : auxDef_11488 s N e err) {g m k r : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {f : Fin r → P.K}
    (hB : auxDef_12992 g P T m k f) (hF : ∀ i, aevalDef_11 P m k (f i)) (F : Type) [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) (hy : AuxNs3351 P.x y) :
    aux_sym_6190 (e g (finrank ℚ F)) (y ∘ T) ∨
      ∃ (b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K)) (δ : P.K) (z : AuxStruct13 P.K F), δ ≠ 0 ∧
        auxDef_11380 (g + 1) (aux_sym_1085 P b) T ∧ aux_sym_8946.auxDef_5423 (aux_sym_1085 P b) T ∧
        auxDef_12992 g (aux_sym_1085 P b) T m k (fun i => f i / δ ^ m) ∧
        (∀ i, aevalDef_11 (aux_sym_1085 P b) m k (f i / δ ^ m)) ∧ z.val ∘ P.x = y ∧
        AuxNs168 (s g) (N g) (err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)) (aux_sym_1085 P b) T z := by
  obtain ⟨b, δ, hδ, hD, h_step_4656⟩ := derivation_ne_zero_lem_3 P T hB.1
  have hT : auxDef_11380 (g + 1) (aux_sym_1085 P b) T := aux_lem_27403 hS hB.1
  rcases h_step_15831 g (aux_sym_1085 P b) T hT hB.1 hD F y hy with hE | ⟨z, hzy, hz⟩
  · exact Or.inl hE
  exact Or.inr ⟨b, δ, z, hδ, hT, hD, of_derivation_lem_147 h_step_4656 hB, fun i => of_derivation_lem_86 h_step_4656 (hF i),
    hzy, hz⟩

end aux_sym_5167.AuxNs5494.Dual
