import Proofs.Matrix.MatrixComplexFilter21

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832
open Matrix Complex aux_sym_9078 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial Sum

variable {M : ℕ}
abbrev auxDef_2886 (𝒥 : AuxNs536 g r M) := AuxNs119 (g + r) ⊕ aux_sym_3063 g r M ⊕ Fin 𝒥.n
abbrev aux_sym_584 (G ω : ℕ) := Bool × Option (Fin ω) × AuxNs119 G
abbrev aux_sym_6058 (𝒥 : AuxNs536 g r M) (n ω : ℕ) := (auxDef_2886 𝒥 ⊕ aux_sym_584 (g + r) ω) ⊕ (Fin n × auxDef_2886 𝒥) ⊕ Fin ω ⊕ (Fin n × aux_sym_3063 g r M)
def aux_sym_378 {𝒥 : AuxNs536 g r M} {n ω : ℕ} (x : aux_sym_6058 𝒥 n ω → ℂ) (ε : Bool) : aux_sym_3628 (g + r) := Matrix.of fun i j =>
  x (inl (inr (ε, none, (i, j)))) + ∑ s, x (inr (inr (inl s))) * x (inl (inr (ε, some s, (i, j))))
structure Germ {𝔲 : Sub r} (D : AuxNs462 g r M 𝔲) (𝔮 : Lie (g + r)) (p : aux_sym_3628 (g + r)) (K : Subfield ℂ) (𝒥 : AuxNs536 g r M)
    (z ω : ℕ) {u : ℕ} (S : Fin u → AuxNs4330 r ℚ) (T : aux_sym_3628 (g + r)) (x : aux_sym_6058 𝒥 (z + u) ω → ℂ) : Prop where
  adm : aux_sym_7570 𝔮 T
  mem : T ∈ 𝒥.Ω
  loc : T ∈ D.aux_decl_367 F.aux_sym_4014 p
  val : ∀ k, x (inl (inl k)) = 𝒥.η T k
  rel : T * aux_sym_378 x true = aux_sym_378 x false
  det : (aux_sym_378 x true).det ≠ 0
  tan : ∀ P, Over K P → eval (fun k => x (inl k)) P = 0 → ∀ j,
    ∑ k, eval (fun k => x (inl k)) (pderiv k P) * Sum.elim (fun k => x (inr (inl (j, k)))) (fun _ => 0) k = 0
  aux_sym_5993 : ∀ j, ∃ Δ : aux_sym_3628 (g + r), Δ.IsSymm ∧ ∀ k, x (inr (inl (j, k))) = aux_decl_308 𝒥.η T Δ k
  aux_sym_3150 : ∀ i k, x (inr (inl (Fin.natAdd z i, inr (inl k)))) =
    ((aux_sym_9275 (S i) k - aux_sym_9275 (S i) 𝒥.c₀ : ℚ) : ℂ) * x (inl (inl (inr (inl k))))
  inv : ∀ j j', ∑ k, x (inr (inr (inr (j, k)))) * x (inr (inl (j', inr (inl k)))) = if j = j' then 1 else 0
  min : ∀ 𝒳 : Set (Set (aux_sym_3628 (g + r))), 𝒳.Countable → (∀ X ∈ 𝒳, ∃ 𝔩 T, aux_sym_5787 𝔩 T ∧ X = aux_sym_179 𝔩 T) →
    (∀ T' ∈ aux_sym_10858 g r, co M T' 𝒥.c₀ ≠ 0 →
      (∀ f, aux_sym_7729 K f → f (F.aux_sym_138 (co M) 𝒥.c₀ T) = 0 → f (F.aux_sym_138 (co M) 𝒥.c₀ T') = 0) → T' ∈ ⋃₀ 𝒳) →
    ∃ X ∈ 𝒳, T ∈ X ∧ ∀ 𝔩, aux_sym_5787 𝔩 T → X ⊆ aux_sym_179 𝔩 T → ω ≤ aux_sym_5355 (𝔩 ⊓ aux_sym_2974 𝔲 T) T

theorem matrix_complex_of_eventually_lem_2 (aux_sym_8407 : aux_sym_10729) (𝒥 : AuxNs536 g r M) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : E → complexDef_648 (g + r)} {w : E}
    (hB : AnalyticAt ℂ B w) (h : ∀ᶠ s in 𝓝 w, Matrix.of (B s) ∈ 𝒥.Ω) (k : auxDef_2886 𝒥) :
    AnalyticAt ℂ (fun s => 𝒥.η (Matrix.of (B s)) k) w ∧ ∀ y, HasDerivAt (fun t : ℂ => 𝒥.η (Matrix.of (B (w + t • y))) k)
      (aux_decl_308 𝒥.η (Matrix.of (B w)) (Matrix.of (fderiv ℂ B w y)) k) 0 := by
  obtain ⟨m1, aux_sym_1112, -, ψ, a1, a2⟩ := 𝒥.op _ h.self_of_nhds
  have hm := h.mono fun s hs => (𝒥.op _ hs).1
  obtain ⟨Ψ, p1, p2⟩ : ∃ Ψ : complexDef_648 (g + r) → ℂ, AnalyticAt ℂ Ψ (B w) ∧
      ∀ᶠ T' : aux_sym_3628 (g + r) in 𝓝[aux_sym_10858 g r] (Matrix.of (B w)), 𝒥.η T' k = Ψ T' := by
    rcases k with k | k | k
    · exact ⟨fun T' => T' k.1 k.2, analyticAt_pi_iff.1 (analyticAt_pi_iff.1
        (analyticAt_id : AnalyticAt ℂ (fun (T' : complexDef_648 (g + r)) i j => T' i j) (B w)) k.1) k.2,
        Eventually.of_forall fun _ => rfl⟩
    · exact ⟨_, matrix_complex_lem_25 aux_sym_8407 m1 aux_sym_1112 k, Eventually.of_forall fun _ => rfl⟩
    · exact ⟨fun T' => ψ T' k, analyticAt_pi_iff.1 a1 k, a2.mono fun T' e => congrFun e k⟩
  have t : Tendsto (fun s => Matrix.of (B s)) (𝓝 w) (𝓝[aux_sym_10858 g r] (Matrix.of (B w))) :=
    tendsto_nhdsWithin_iff.2 ⟨hB.continuousAt, hm⟩
  have e : (fun s => 𝒥.η (Matrix.of (B s)) k) =ᶠ[𝓝 w] Ψ ∘ B := t.eventually p2
  have aux_sym_5420 := (p1.comp hB).congr e.symm
  refine ⟨aux_sym_5420, fun y => ?_⟩
  have e2 : (fun t : ℂ => 𝒥.η (Matrix.of (B w) + t • Matrix.of (fderiv ℂ B w y)) k) =ᶠ[𝓝 0]
      fun t => Ψ (B w + t • fderiv ℂ B w y) :=
    (complex_tendsto_lem_9 m1 (matrix_complex_of_eventually_lem hB.differentiableAt (hm.mono fun _ a => a.1) y)).eventually p2
  rw [aux_decl_308, e2.deriv_eq, (complex_deriv_of_norm_lem_11 p1.differentiableAt _).deriv]
  have := complex_deriv_of_norm_lem_11 aux_sym_5420.differentiableAt y
  rwa [e.fderiv_eq, fderiv_comp w p1.differentiableAt hB.differentiableAt] at this

theorem aux_sym_5864 (G : AuxStruct184) (l : aux_sym_3875) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm) {γ : aux_sym_5458 (g + r)} (hγ : AuxNs3229 γ)
    {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) : (∃ 𝔩 T', aux_sym_5787 𝔩 T' ∧ aux_sym_47 γ.1 '' aux_sym_179 (aux_sym_2974 𝔲 T) T = aux_sym_179 𝔩 T') ∧
    (T ∈ aux_sym_47 γ.1 '' aux_sym_179 (aux_sym_2974 𝔲 T) T → aux_sym_47 γ.1 '' aux_sym_179 (aux_sym_2974 𝔲 T) T ⊆ aux_sym_179 (aux_sym_2974 𝔲 T) T) := by
  have A := (((l.fld_1691 g r).2.2 T hT).2.2.2.2.2 𝔲 hu).1
  obtain ⟨t1, t2, aux_sym_9222, aux_sym_8421⟩ := (aux_lem_4573 G l hγ (aux_lem_30314 G l hγ 𝔲 hT)).2.2 T hT
  refine ⟨⟨_, _, t1 (A.aux_sym_9307 l), aux_sym_9222⟩, fun h => ?_⟩
  rw [aux_sym_9222] at h ⊢
  have A' := (t2 A).aux_lem_26489.1 h
  rw [← (t2 A).aux_eq_lem_15017 A']
  refine ((l.fld_256 g r _ T (A'.aux_sym_9307 l)).2.2.2.1 _ (A.aux_sym_9307 l)).2.2.2.1.2 ?_
  rw [(t2 A).aux_eq_lem_13396 l A', aux_sym_8421]
  exact aux_le_lem_2017 (le_inf (sup_le (A'.aux_le_lem_7911 l) le_sup_right) le_rfl) T

def complexDef_459 : Prop := ∀ {g r M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (aux_sym_6119 g M))}, aux_sym_8606 g M c 𝒯 →
  ∀ {𝔲 : Sub r} {D : AuxNs462 g r M 𝔲}, D.Spec → ∀ {𝔮 : Lie (g + r)}, aux_decl_215 g 𝔲 ≤ 𝔮 → ∀ {𝒮 : Set (AuxNs536 g r M)},
    (∀ T ∈ aux_sym_10858 g r, ∃ 𝒥 ∈ 𝒮, T ∈ 𝒥.Ω) → ∀ {u : ℕ} {S : Fin u → AuxNs4330 r ℚ}, (∀ i, S i ∈ 𝔲) →
    (∀ a : Fin u → ℂ, ∑ i, a i • aux_sym_267 (aux_sym_4062 (S i)) = 0 → ∀ i, a i = 0) → ∀ {p : aux_sym_3628 (g + r)}, aux_sym_7570 𝔮 p →
      ∃ 𝒥 ∈ 𝒮, ∃ ω ∈ Set.Iic (aux_sym_5355 𝔮 p), ∃ T x, Germ D 𝔮 p 𝒥.k₀ 𝒥 (D.aux_sym_7125 p) ω S T x
end aux_sym_2832
