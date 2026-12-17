import Proofs.IntermediateField.IntermediateFieldMvpolyIdealNe2
import Proofs.NumberField.NumberFieldFinrank4
import Proofs.MvPolynomial.MvpolySubmoduleIdeal22
set_option autoImplicit false

namespace AuxNs4500
open AuxNs5267 MvPolynomial IntermediateField Filter aux_sym_10583 AuxNs ENNReal Matrix
noncomputable section
theorem aux_decl_70 {ι τ : Type} [Fintype ι] [Fintype τ] (a : τ → MvPolynomial ι aux_sym_7787) {d : ℕ} (h : ∀ j, (a j).IsHomogeneous d) :
    ∃ C : ℝ, ∀ z, aux_decl_372 (fun j => aeval z (a j)) ≤ d * aux_decl_372 z + C := by
  by_contra! q
  have σ : AuxStruct286 := ⟨ℕ, hyperfilter ℕ, Nat.cast, tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop⟩
  choose z hz using fun i : σ.I => q (σ.J i)
  obtain ⟨w, e⟩ := AuxNs5267.aux_sym_9861.eventually_eq_lem_52 z
  have e' := eventually_all.2 fun j => AuxNs5267.aux_sym_9861.eventually_aeval_eq_of_mvpoly_lem_3 (MvPolynomial.map (algebraMap aux_sym_7787 σ.Q) (a j)) (fun _ => a j) (a j).support
    (fun _ _ => notMem_support_iff.1) (fun α => by rw [coeff_map]; exact σ.aux_lem_23897 _) w
  obtain ⟨C, hC⟩ := σ.eventually_le_lem_47 (fun j => aeval w (MvPolynomial.map (algebraMap aux_sym_7787 σ.Q) (a j))) w (fun c => by
    obtain ⟨i, a1, a2, a3, aux_sym_6438⟩ := (e.and (e'.and (σ.aux_lem_22072.and (σ.aux_sym_6638.eventually_ge_atTop 0)))).exists
    have := hz i
    rw [← a1, ← funext a2, funext fun j => (congrArg (σ.rep · i) (congrFun c j)).trans a3, aux_sym_10840] at this
    exact this.not_ge (add_nonneg (mul_nonneg d.cast_nonneg (aux_le_lem_7207 _)) aux_sym_6438)) 1 d one_ne_zero fun O o => by
      rw [map_one, one_mul, pow_one]
      refine Finset.sup_le fun j _ => ?_
      have := AuxNs5267.aux_sym_9861.aux_lem_351 O ((h j).map (algebraMap aux_sym_7787 σ.Q)) w 1 (d := 1) fun α _ => by
        rw [mul_one, coeff_map]; exact (O.valuation_le_one_iff _).2 (o _)
      rwa [mul_one, mul_one] at this
  obtain ⟨i, a1, a2, a3, aux_sym_6438⟩ := (e.and (e'.and (hC.and (σ.aux_sym_6638.eventually_ge_atTop C)))).exists
  rw [funext a2, a1, Nat.cast_one, one_mul] at a3
  exact (hz i).not_ge (a3.trans (add_le_add le_rfl aux_sym_6438))
theorem aux_sym_10453.smul {ι : Type} [Fintype ι] {g : (ι → aux_sym_7787) → ι → aux_sym_7787} {δ k : ℕ} (hg : ∀ (c : aux_sym_7787) y, g (c • y) = c ^ δ • g y) {c : aux_sym_7787}
    (c0 : c ≠ 0) {z : ι → aux_sym_7787} : aux_sym_10453 aux_decl_372 g δ (1 * (k + 1)) z → aux_sym_10453 aux_decl_372 g δ k (c • z) :=
  aux_sym_10453.map aux_le_lem_7207 (Z := fun v w => ∃ c : aux_sym_7787, c ≠ 0 ∧ w = c • v) (C := 0) (fun v _ ⟨c, c0, e⟩ => ⟨_, pow_ne_zero δ c0, e ▸ hg c v⟩)
    (fun v _ ⟨c, c0, e⟩ => by rw [e, aux_eq_lem_2850 v c0, Nat.cast_one, one_mul, add_zero]) ⟨c, c0, rfl⟩
structure AuxStruct28 (σ : AuxStruct286) where
  (M δ : ℕ)
  two : 2 ≤ δ
  f : σ.I → Fin (M + 1) → AuxStruct153 M aux_sym_7787
  fld_2081 : ∀ i j, (f i j).IsHomogeneous δ
  F : Fin (M + 1) → AuxStruct153 M σ.Q
  lim : ∀ j α, ∀ᶠ i in σ.U, σ.rep ((F j).coeff α) i = (f i j).coeff α
  I : Ideal (AuxStruct153 M σ.Q)
  prime : I.IsPrime
  hom : Hom I
  maps : ∀ P ∈ I, bind₁ F P ∈ I
  nd : ∀ x : Fin (M + 1) → σ.Q, I ≤ aux_sym_407 σ.Q x → aux_sym_387 F x = 0 → x = 0
variable {σ : AuxStruct286}
def AuxStruct28.P (D : AuxStruct28 σ) : Set (Fin (D.M + 1) → σ.Q) := {x | x ≠ 0 ∧ D.I ≤ aux_sym_407 σ.Q x ∧ (∀ j, aux_sym_9152 (x j)) ∧
  ∀ k, ∀ᶠ i in σ.U, aux_sym_10453 aux_decl_372 (aux_sym_387 (D.f i)) D.δ k fun j => σ.rep (x j) i}
structure AuxStruct249 (σ : AuxStruct286) extends AuxStruct28 σ where
  κ : ℕ
  pos : 0 < κ
  dim : Algebra.trdeg σ.Q (AuxStruct153 M σ.Q ⧸ I) = (κ + 1 : ℕ)
  aux_sym_472 : ∀ x ∈ toAuxStruct28.P, ∃ c : σ.Q, c • aux_sym_387 F x ∈ toAuxStruct28.P
  dense : ∀ (G : AuxStruct153 M σ.Q) e, G.IsHomogeneous e → G ∉ I → ∃ x ∈ toAuxStruct28.P, eval x G ≠ 0
def AuxStruct249.aux_sym_3136 (D : AuxStruct249 σ) : Prop := (∀ G ∈ D.I, G.IsHomogeneous 1 → G = 0) ∧ ∀ (L : Type) [Field L] [Algebra σ.Q L] (x : Fin (D.M + 1) → L),
  aux_sym_407 σ.Q x = D.I → ∀ a ∈ adjoin σ.Q (Set.range x), (∀ O : ValuationSubring L, Over σ.Q O → O.valuation a ≤ aux_sym_9734 O x) →
    a ∈ Submodule.span σ.Q (Set.range x)
structure AuxStruct77 (σ : AuxStruct286) extends AuxStruct249 σ where
  aux_sym_7045 : toAuxStruct249.aux_sym_3136
  frame : 1 ∈ toAuxStruct28.P ∧ ∀ j, Pi.single j 1 ∈ toAuxStruct28.P
  s : ℕ
  y : Fin s → Fin (M + 1) → σ.Q
  mem : ∀ i, y i ∈ toAuxStruct28.P ∧ y i 0 = 1
  one : σ.aux_sym_9676 y.uncurry = 1
  aux_sym_3724 : aux_sym_7622 (adjoin ℚ (Set.range y.uncurry)) I F
abbrev AuxStruct77.E (D : AuxStruct77 σ) : IntermediateField ℚ σ.Q := adjoin ℚ (Set.range D.y.uncurry)
abbrev AuxStruct77.J (D : AuxStruct77 σ) : Ideal (AuxStruct153 D.M D.E) := D.I.comap (MvPolynomial.map (algebraMap D.E σ.Q))
def auxDef_12687 : Prop := ¬ aux_sym_270 → ∃ σ, Nonempty (AuxStruct249 σ)
def AuxNs6120 : Prop := ∀ σ, AuxStruct249 σ → ∃ D : AuxStruct249 σ, D.aux_sym_3136
def auxDef_4493 : Prop := ∀ σ (D : AuxStruct28 σ), (∀ x ∈ D.P, ∀ c : σ.Q, c ≠ 0 → aux_sym_9152 c → c • x ∈ D.P) ∧ (∀ j, (D.F j).IsHomogeneous D.δ) ∧
  ∀ E : IntermediateField ℚ σ.Q, aux_sym_7622 E D.I D.F → ∃ (t : ℕ) (G : Fin (D.M + 1) → Fin (D.M + 1) → AuxStruct153 D.M σ.Q), ∀ i,
    X i ^ (t + D.δ) - ∑ j, G i j * D.F j ∈ D.I ∧ ∀ j, (G i j).IsHomogeneous t ∧ ∀ α, (G i j).coeff α ∈ E
def auxDef_12162 : Prop := ∀ σ (D : AuxStruct249 σ), D.aux_sym_3136 → ∃ σ', Nonempty (AuxStruct77 σ')
def aux_sym_2880 : Prop := ∀ σ (D : AuxStruct77 σ), ∃ C ≠ ⊤, ∀ x ∈ D.P, σ.aux_sym_9676 x ≤ C
def aux_sym_7320 : Prop := ∀ σ (D : AuxStruct77 σ), ∃ (A : AuxStruct17 D.J) (C₀ : ℝ≥0∞), C₀ ≠ ⊤ ∧ ∀ a m, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) σ.Q,
  C.det ≠ 0 ∧ ∀ x : Fin m → Fin (D.M + 1) → σ.Q, (∀ i, x i ∈ D.P) → AuxNs292 D.J D.κ x → σ.aux_sym_9676 (C *ᵥ aux_sym_4751 (A.P a) x) ≤ C₀
def aux_decl_891 : Prop := auxDef_4493 → aux_sym_2880 → aux_sym_8538 → aux_sym_672 → matrixDetAlgHomDef_5 → aux_sym_7320
def aux_sym_10572 : Prop := ∀ σ (D : AuxStruct77 σ), ∃ (A : AuxStruct17 D.J) (B : ∀ a, Matrix (Fin (A.r a)) (Fin (A.r a)) σ.Q) (Y : Set (Fin (D.M + 1) → σ.Q)),
  (∀ a, (B a).det ≠ 0) ∧ (∀ (G : AuxStruct153 D.M σ.Q) e, G.IsHomogeneous e → G ∉ D.I → ∃ x ∈ Y, eval x G ≠ 0) ∧ ∀ x ∈ Y, x ∈ D.P ∧
    ∀ a, ∀ z ∈ ({x, aux_sym_387 D.F x} : Set (Fin (D.M + 1) → σ.Q)), σ.aux_sym_9676 (B a *ᵥ fun j => aeval z (A.P a j)) = 0
def auxDef_2173 : Prop := auxDef_4493 → auxDef_6004 → auxDef_3486 → aux_sym_7320 → aux_sym_10572
def auxDef_11421 : Prop := auxDef_4493 → auxDef_11151 → aux_sym_2880 → aux_sym_10572 → ∀ σ, IsEmpty (AuxStruct77 σ)

theorem aux_lem_2887 (red : auxDef_12687) (aux_sym_2804 : AuxNs6120) (aux_sym_5353 : auxDef_4493) (sat : auxDef_6004) (aux_sym_3724 : auxDef_11151) (aux_sym_7649 : auxDef_12162) (hb : aux_sym_2880) (aux_sym_6865 : aux_sym_8538) (loc : aux_sym_672) (aux_sym_3640 : matrixDetAlgHomDef_5)
    (aux_sym_838 : aux_decl_891) (det : auxDef_3486) (cr : auxDef_2173) (en : auxDef_11421) : aux_sym_270 := by_contra fun h => by
  obtain ⟨σ, ⟨D⟩⟩ := red h
  obtain ⟨D, c⟩ := aux_sym_2804 σ D
  obtain ⟨σ, ⟨G⟩⟩ := aux_sym_7649 σ D c
  exact (en aux_sym_5353 aux_sym_3724 hb (cr aux_sym_5353 sat det (aux_sym_838 aux_sym_5353 hb aux_sym_6865 loc aux_sym_3640)) σ).false G

end
end AuxNs4500
