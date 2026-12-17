import Proofs.IntermediateField.IntermediateFieldMvpolySubgroup2
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEq19
import Proofs.MvPolynomial.MvpolyComplexDerivMem2
import Proofs.MvPolynomial.MvpolyComplexAnalytic7
import Proofs.Convex.ConvexComplexDeriv
import Proofs.MvPolynomial.MvpolyIdealAlgHom9
import Proofs.MvPolynomial.MvpolyIdealComplexLe2

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs6415.AuxNs2935
open aux_sym_6671 MvPolynomial AuxNs6332 AuxNs6332.aux_sym_10287 AuxNs6211 U.AuxStruct4 aux_sym_4729.K
open aux_sym_9078 (aux_sym_5591)

theorem mvpoly_complex_mem_of_card_lem {D : AuxStruct54} {κ μ : Type} [Fintype κ] [Fintype μ] {θ : aux_sym_3583 D.n ℝ → κ → ℂ} (c : aux_sym_298.AuxStruct68 D) (aux_sym_5420 : AnalyticOnNhd ℂ (fun v => θ (c.pt v)) c.Ω)
    (li : complex_aux_2 c.Ω fun v => θ (c.pt v)) (aux_sym_6987 : complexDef_2 c.Ω fun v => θ (c.pt v)) {k R : ℕ} {a₀ : μ → MvPolynomial κ ℂ} (aux_sym_5270 : 0 < k)
    (h : ∀ m, (a₀ m).IsHomogeneous k) (aux_sym_1850 : AuxNs262 D.X θ fun y => AuxNs283 a₀ (θ y)) (b : aux_sym_6058 R) (n : Fintype.card κ ≤ R) (n' : Fintype.card μ ≤ R)
    (l : k ≤ R) (y : aux_sym_7604 R (· ∈ aux_sym_10149 D.X θ)) (y' : aux_sym_7604 R (· ∈ aux_sym_10149 D.X fun y => AuxNs283 a₀ (θ y))) : ∃ a : μ → MvPolynomial κ ℂ,
      (∀ m, (a m).IsHomogeneous k ∧ AuxNs30 (A 90 R) (a m)) ∧ ∀ y ∈ D.X, aux_sym_5591 (AuxNs283 a₀ (θ y)) (AuxNs283 a (θ y)) := by
  classical
  have aux_sym_795 : AuxNs262 c.Ω (fun v => θ (c.pt v)) fun v => AuxNs283 a₀ (θ (c.pt v)) := fun v m =>
    let ⟨u, t, e, P, p1, p2, aux_sym_838⟩ := aux_sym_1850 _ (c.bij.1 v m).1; ⟨u, t, e, P, p1, p2, fun w o => aux_sym_838 _ (c.bij.1 w o).1⟩
  obtain ⟨g₀, L⟩ := AuxNs2739.aux_lem_10531 _ κ μ c.Ω _ k a₀ c.op.1 aux_sym_5420 li aux_sym_5270 h aux_sym_795
  rw [eq_of_complex_lem_24 c θ] at y
  rw [eq_of_complex_lem_24 c fun y => AuxNs283 a₀ (θ y)] at y'
  have z : 0 ∉ aux_sym_10149 c.Ω fun v => AuxNs283 a₀ (θ (c.pt v)) := fun ⟨v, m, s, s0, e⟩ => smul_ne_zero s0 (aux_sym_795 v m).1 e.symm
  obtain ⟨a, a1, a2⟩ := small AuxNs755.aux_sym_7632 AuxNs755.aux_sym_4091 b n n' l y y' z g₀ fun γ d g x m =>
    aux_sym_216 AuxNs4493.aux_sym_7911 AuxNs4493.aux_sym_6944 c.op.1 c.op.2.2.1 aux_sym_5420.differentiableOn aux_sym_6987 aux_sym_5270 z d g (L _ (g 0 (Metric.mem_ball_self one_pos))) m
  exact ⟨a, a1, fun y m => a2 _ ((eq_of_complex_lem_24 c θ).le (aux_lem_10049 θ m))⟩
theorem aux_sym_3763 {B κ ι : Type} [Fintype κ] [Fintype ι] {X : Set B} {η : B → κ → ℂ} {Z : B → ι → ℂ} {R : ℕ} (b : aux_sym_6058 R) (n : Fintype.card κ ≤ R)
    (n' : Fintype.card ι ≤ R) (h : aux_sym_7604 R (complexDef_366 X η Z)) : aux_sym_7604 (A 1 R) (· ∈ aux_sym_10149 X η) := by
  have : aux_sym_2733 (aux_sym_4813 b) (Fintype.card κ) 0 := ⟨n⟩
  have : aux_sym_2733 (aux_sym_4813 b) (Fintype.card ι) 0 := ⟨n'⟩
  have : aux_sym_2733 (aux_sym_4813 b) R 0 := ⟨le_rfl⟩
  have h1 := aux_sym_7622.aux_decl_157 (s := aux_sym_4813 b) h
  have h2 := (aux_sym_7622.ex (T := auxDef_12410) (S := fun _ x z => complexDef_366 X η Z (x, z)) (h := h1)).aux_decl_314 (S' := fun _ x => x ∈ aux_sym_10149 X η) fun _ x =>
    ⟨fun ⟨y, m, s, s0, e⟩ => ⟨(1 : ℂ) • Z y, y, m, s, 1, s0, one_ne_zero, Prod.ext e rfl⟩,
      fun ⟨_, y, m, s, _, s0, _, e⟩ => ⟨y, m, s, s0, congrArg Prod.fst e⟩⟩
  exact aux_lem_3209 b (h := h2)
section
variable {n r M R R' : ℕ} {L : MatrixSumStruct n} {J J' : Fin n → ℝ} {θ : Fin r → aux_sym_2504 L J → ℂ} {Λ : Subgroup (GL (Fin n) ℤ)} {ζ : ℂ}
theorem aux_iff_lem_1856 : MvpolyComplexCardStruct2 L J θ Λ R ζ ↔ mvpolySubgroupComplexDef_9 L (aux_sym_94 L J) (aux_sym_3558 L J) (fun _ => Λ) θ 0 R ζ :=
  ⟨fun h => ⟨h.card, (let ⟨k, a, b, c, e⟩ := h.form
      ⟨k, a, b, fun i => (iff_of_subgroup_complex_lem_3 L).1 (c i), fun j f hf => e j f ((iff_of_subgroup_complex_lem_3 L).2 hf)⟩), h.ne, h.sep, h.alg, h.eqn⟩,
   fun ⟨a, ⟨k, b, c, e, g⟩, p, q, s, t⟩ =>
    ⟨a, ⟨k, b, c, fun i => (iff_of_subgroup_complex_lem_3 L).2 (e i), fun j f hf => g j f ((iff_of_subgroup_complex_lem_3 L).1 hf)⟩, p, q, s, t⟩⟩
theorem aux_iff_lem_1339 : MvpolyComplexCardStruct2 L J θ (aux_sym_5807 L J M) R ζ ↔ AuxNs400 L J θ M R ζ :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩⟩
theorem aux_lem_2986 (h : MvpolyComplexCardStruct2 L J θ Λ R ζ) (l : R ≤ R') : MvpolyComplexCardStruct2 L J θ Λ R' ζ :=
  have s : ∀ {σ} {P : MvPolynomial σ ℤ}, aux_sym_1601 R P → aux_sym_1601 R' P := fun u => ⟨u.1.trans l, fun m => (u.2 m).trans (Nat.cast_le.2 l)⟩
  ⟨h.card.trans l, h.form.imp fun _ u => ⟨u.1, u.2.1.trans l, u.2.2⟩, h.ne, h.sep, h.alg.imp fun _ u => ⟨u.1, s u.2.1, u.2.2⟩,
    h.eqn.imp fun _ u => u.imp fun _ u => ⟨fun P m => s (u.1 P m), u.2⟩⟩
theorem aux_eq_lem_7172 (m : J ∈ aux_sym_94 L J') (h : MvpolyComplexCardStruct2 L J θ Λ R ζ) : ∃ θ', MvpolyComplexCardStruct2 L J' θ' Λ R ζ ∧ aux_decl_194 L J' θ' = aux_decl_194 L J θ := by
  obtain ⟨θ', p, q⟩ : ∃ θ', mvpolySubgroupComplexDef_9 L (aux_sym_94 L J') (aux_sym_3558 L J') (fun _ => Λ) θ' 0 R ζ ∧
      complexDef_326 L (aux_sym_94 L J') (aux_sym_3558 L J') θ' = complexDef_326 L (aux_sym_94 L J) (aux_sym_3558 L J) θ := by
    rw [← aux_eq_lem_2490 L m, ← aux_eq_lem_1704 L m]
    exact ⟨θ, aux_iff_lem_1856.1 h, rfl⟩
  exact ⟨θ', aux_iff_lem_1856.2 p, q⟩
end
theorem aux_sym_204 {G : Type} [Group G] {Γ Λ : Subgroup G} {T : Finset G} (h : ∀ γ ∈ Λ, ∃ t ∈ T, t⁻¹ * γ ∈ Γ) :
    Γ.relIndex Λ ≠ 0 ∧ Γ.relIndex Λ ≤ T.card := by
  choose t t1 t2 using fun q : Λ ⧸ Γ.subgroupOf Λ => h _ q.out.2
  have i : Function.Injective fun q => (⟨t q, t1 q⟩ : T) := fun q q' e => by
    have := mul_mem (inv_mem (t2 q)) (t2 q')
    rw [← show t q = t q' from congrArg Subtype.val e, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this
    exact (QuotientGroup.out_eq' q).symm.trans (((QuotientGroup.eq (s := Γ.subgroupOf Λ) (a := q.out) (b := q'.out)).2 this).trans (QuotientGroup.out_eq' q'))
  have := Finite.of_injective _ i
  exact ⟨Nat.card_pos.ne', (Nat.card_le_card_of_injective _ i).trans_eq (Nat.card_eq_finsetCard T)⟩
theorem aux_sym_192 {n r : ℕ} {L : MatrixSumStruct n} {J J' : Fin n → ℝ} (m : J' ∈ aux_sym_94 L J) (Θ : Fin r → aux_sym_2504 L J → ℂ) : ∃ aux_sym_2771 : Fin r → aux_sym_2504 L J' → ℂ,
    (∀ Λ R ζ, MvpolyComplexCardStruct2 L J' aux_sym_2771 Λ R ζ ↔ MvpolyComplexCardStruct2 L J Θ Λ R ζ) ∧ ∀ Λ M R, AuxNs21 L J' aux_sym_2771 Λ M R → AuxNs21 L J Θ Λ M R := by
  obtain ⟨aux_sym_2771, p, q⟩ : ∃ aux_sym_2771, complexDef_326 L (aux_sym_94 L J') (aux_sym_3558 L J') aux_sym_2771 = complexDef_326 L (aux_sym_94 L J) (aux_sym_3558 L J) Θ ∧ ∀ Λ R ζ,
      mvpolySubgroupComplexDef_9 L (aux_sym_94 L J') (aux_sym_3558 L J') (fun _ => Λ) aux_sym_2771 0 R ζ ↔ mvpolySubgroupComplexDef_9 L (aux_sym_94 L J) (aux_sym_3558 L J) (fun _ => Λ) Θ 0 R ζ := by
    rw [aux_eq_lem_2490 L m, aux_eq_lem_1704 L m]
    exact ⟨Θ, rfl, fun _ _ _ => .rfl⟩
  replace p : aux_decl_194 L J' aux_sym_2771 = aux_decl_194 L J Θ := p
  have k := fun Λ R ζ => aux_iff_lem_1856.trans ((q Λ R ζ).trans aux_iff_lem_1856.symm)
  refine ⟨aux_sym_2771, k, fun Λ M R ⟨r, θ, ξ, 𝒬, a, b, c, d⟩ => ?_⟩
  obtain ⟨θ', c1, c2⟩ := aux_eq_lem_7172 m (aux_iff_lem_1339.2 b)
  rw [aux_eq_lem_1778 (aux_eq_lem_2490 L m)] at c1
  exact ⟨r, θ', ξ, 𝒬, (k ..).1 a, aux_iff_lem_1339.1 c1, c, fun y u => by rw [← p, c2]; exact d y ((aux_eq_lem_2490 L m).ge u)⟩

end aux_sym_4729.AuxNs6415.AuxNs2935
