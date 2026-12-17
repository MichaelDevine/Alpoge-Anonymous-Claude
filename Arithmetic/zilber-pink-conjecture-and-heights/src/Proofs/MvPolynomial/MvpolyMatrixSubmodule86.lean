import Proofs.Matrix.MatrixSubgroupComplex9
import Proofs.Complex.ComplexLe4
import Proofs.Finset.FinsetIUnionLe
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq27
import Proofs.Matrix.MatrixSubmoduleLinearMapEq59
import Proofs.MvPolynomial.MvpolyMatrixRingHomIff4

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.aux_sym_8303
open Matrix aux_sym_6671 AuxNs1671 Set MvPolynomial
open aux_sym_2832.aux_sym_220 (aux_sym_840 aux_lem_14402 aux_sym_10057 aux_lem_6636 ne_zero_of_complex_lem_74)
open aux_sym_4729.B.AuxNs1994 (aux_decl_11 aux_sym_369)
open aux_sym_3620 (AuxNs6792 AuxNs781 Le aux_sym_10407)
open AuxNs893.A (aux_sym_3433 aux_lem_25890 aux_sym_1960 aux_sym_2730)
open aux_sym_9078.F (aux_sym_4243)

section
variable {P κ : Type} {X Y : Set P} {θ : P → κ → ℂ} {b : ℕ}
theorem aux_lem_22682 (h : AuxNs6792 X θ univ b Y) : aux_sym_9078.F.aux_sym_223 X (aux_sym_4243 θ) Y := by
  obtain ⟨𝒢, a, rfl⟩ := h
  exact ⟨(fun P τ => eval (θ τ) P) '' 𝒢, image_subset_iff.2 fun P m => let ⟨⟨k, _, u⟩, v⟩ := a P m; ⟨k, P, u, v, rfl⟩,
    Set.ext fun σ => and_congr_right fun _ => by rw [forall_mem_image]⟩
theorem aux_exists_lem_57 (no : aux_sym_9078.F.AuxStruct322 X (aux_sym_4243 θ)) (h : aux_sym_9078.F.aux_sym_223 X (aux_sym_4243 θ) Y) : ∃ b, AuxNs6792 X θ univ b Y := by
  obtain ⟨Z, ⟨⟨b, c⟩, l⟩, m⟩ := no.wf {Z | (∃ b, AuxNs6792 X θ univ b Z) ∧ Y ⊆ Z} ⟨X, ⟨0, ∅, by simp, by simp⟩, aux_sym_840 h⟩
    fun Z z => z.1.elim fun _ => aux_lem_22682
  refine ⟨b, (l.antisymm fun σ u => by_contra fun n => ?_) ▸ c⟩
  obtain ⟨_, ⟨e, Q, p, q, rfl⟩, w, v⟩ := ne_zero_of_complex_lem_74 h (aux_sym_840 (aux_lem_22682 c) u) n
  have k : AuxNs6792 X θ univ (max b e) {τ ∈ X | ∀ P ∈ ({Q} : Set _), eval (θ τ) P = 0} :=
    ⟨{Q}, by rintro _ rfl; exact ⟨⟨e, le_max_right b e, p⟩, q⟩, rfl⟩
  exact v ((m ⟨⟨_, aux_lem_25890 (aux_sym_3433 c (le_max_left b e)) k⟩, fun x y => ⟨l y, aux_sym_840 h y, by rintro _ rfl; exact w x y⟩⟩
    inter_subset_left u).2.2 Q rfl)
end

variable {n δ : ℕ} {D : aux_sym_2482 n} {μ₀ μ μ' : aux_sym_3583 n ℂ} {Γ : Subgroup (aux_sym_5527 n)} {V : Set (aux_sym_3583 n ℂ)}
theorem aux_iff_lem_928 : Eqv D.aux_decl_417 Γ μ μ' ↔ ∃ γ ∈ Γ, μ' = γ.1.map Int.cast *ᵥ μ :=
  ⟨fun ⟨γ, u, s, v, e⟩ => ⟨γ, u, by
    rwa [show s = 0 from (Submodule.span_le (p := ⊥)).2 (forall_mem_image.2 fun x v => by
      rw [show x = 0 from v]; exact funext fun _ => Rat.cast_zero) v, aux_sym_6671.L.aux_eq_zero_lem_1359, add_zero, mul_one] at e⟩,
    fun ⟨_, u, e⟩ => e ▸ AuxNs1671.AuxStruct23.aux_decl_23 u μ⟩
theorem aux_lem_3013 {F} (h : F ∈ AuxNs1671.aux_sym_4531 D μ₀ Γ) : ∃ δ, F ∈ complexFinsetSumDef_3 D μ₀ Γ δ :=
  let ⟨k, s, f, a, b⟩ := h
  ⟨k + ∑ χ ∈ s, ∑ i, ((χ i).num.natAbs + (χ i).den), k, Nat.le_add_right _ _, s, f, fun χ u => ⟨fun i => by
    have := (Finset.single_le_sum (f := fun i => (χ i).num.natAbs + (χ i).den) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun χ : aux_sym_3583 n ℚ => ∑ i, ((χ i).num.natAbs + (χ i).den)) (fun _ _ => Nat.zero_le _) u)
    exact ⟨le_add_left (le_of_add_le_left this), le_add_left (le_of_add_le_right this)⟩, a χ u⟩, b⟩
theorem aux_sym_7613 (h : AuxNs200 D μ₀ Γ δ V) : aux_sym_9078.F.aux_sym_223 (AuxNs1671.aux_sym_94 D μ₀) (AuxNs1671.aux_sym_4531 D μ₀ Γ) V := h.imp fun _ u =>
  ⟨fun _ v => let ⟨k, _, s, f, a, b⟩ := u.1 v; ⟨k, s, f, fun χ u => (a χ u).2, b⟩, u.2⟩
theorem aux_sym_5862 : AuxNs1671.aux_sym_108 D μ₀ ⊤ = AuxNs1671.aux_sym_94 D μ₀ := sep_eq_self_iff_mem_true.2 fun _ _ => aux_sym_6671.L.aux_sym_4674.2 fun _ => trivial
theorem aux_sym_2578 {P κ : Type} {X : Set P} {Θ : P → κ → ℂ} {σ : aux_sym_3583 n ℂ → P} {W W'} (s : W ⊆ W') : aux_decl_279 X Θ σ W ⊆ aux_decl_279 X Θ σ W' :=
  fun _ ⟨t, x, u, q⟩ => ⟨t, x, s u, q⟩

theorem aux_sym_9119 (fx : aux_sym_3620.aux_sym_4831) (aux_sym_6886 : auxDef_8653) : complexCardDef_2 := by
  intro n D μ₀ p Γ P κ _ X Θ 𝒯 aux_sym_1043 σ b c c' a aux_sym_5355 s0 mp aux_sym_1749 aux_sym_1352 _ le aux_sym_9054 up aux_sym_3750
  have no := (fx.fld_1818 _ _ _ _ _ aux_sym_5355).1
  have hl := fun W h => (((aux_sym_6886 _ D.aux_decl_417 μ₀ p Γ a).1 W).1 h).2
  have key : ∀ W ⊆ AuxNs1671.aux_sym_94 D.aux_decl_417 μ₀, aux_sym_2832.aux_decl_443 (Eqv D.aux_decl_417 Γ) W ⊆ W → aux_decl_11 (AuxNs1671.aux_sym_94 D.aux_decl_417 μ₀) σ (aux_decl_279 X Θ σ W) = W := fun W s h =>
    Subset.antisymm (fun x ⟨u, _, y, v, q⟩ => h ⟨y, v, aux_iff_lem_928.2 ((mp.sep y (s v) x u).1 q)⟩)
      fun x u => ⟨s u, mp.mem (s u), x, u, aux_sym_10057 _⟩
  have aux_sym_10871 := fun W h => key W (aux_sym_840 h) (hl W h).le
  have aux_sym_8599 : AuxNs200 D.aux_decl_417 μ₀ Γ 0 (AuxNs1671.aux_sym_94 D.aux_decl_417 μ₀) := ⟨∅, empty_subset _, by simp⟩
  have sp : ∀ S, AuxNs1671.AuxNs5216 D.aux_decl_417 μ₀ Γ S → S ⊆ AuxNs1671.aux_sym_94 D.aux_decl_417 μ₀ ∧ aux_decl_11 (AuxNs1671.aux_sym_94 D.aux_decl_417 μ₀) σ (aux_decl_279 X Θ σ S) = S := by
    rintro _ ⟨U, -, -, -, rfl⟩
    have s : aux_sym_2832.aux_decl_443 (Eqv D.aux_decl_417 Γ) (AuxNs1671.aux_sym_108 D.aux_decl_417 μ₀ U) ⊆ AuxNs1671.aux_sym_94 D.aux_decl_417 μ₀ := fun x ⟨y, v, q⟩ => (hl _ (aux_sym_7613 aux_sym_8599)).le ⟨y, v.1, q⟩
    refine ⟨s, key _ s fun x ⟨y, ⟨z, v, q⟩, q'⟩ => ⟨z, v, ?_⟩⟩
    obtain ⟨γ, u, rfl⟩ := aux_iff_lem_928.1 q
    obtain ⟨γ', u', rfl⟩ := aux_iff_lem_928.1 q'
    exact aux_iff_lem_928.2 ⟨γ' * γ, mul_mem u' u, (AuxNs1671.AuxStruct23.aux_eq_lem_7710 _ _ _).symm⟩
  have sc : ∀ Y, aux_sym_9078.F.aux_sym_223 (AuxNs1671.aux_sym_94 D.aux_decl_417 μ₀) (AuxNs1671.aux_sym_4531 D.aux_decl_417 μ₀ Γ) Y → aux_sym_9078.F.aux_sym_223 X (aux_sym_4243 Θ) (aux_decl_279 X Θ σ Y) := fun Y y =>
    aux_lem_6636 (fun _ h => h.1) fun q u n => by
      by_cases s : q ∈ aux_decl_279 X Θ σ (AuxNs1671.aux_sym_94 D.aux_decl_417 μ₀)
      · obtain ⟨-, x, v, w⟩ := s
        obtain ⟨F, f, f1, f2⟩ := ne_zero_of_complex_lem_74 y v fun h => n ⟨u, x, h, w⟩
        obtain ⟨δ, f'⟩ := aux_lem_3013 f
        have k : AuxNs200 D.aux_decl_417 μ₀ Γ δ _ := ⟨{F}, singleton_subset_iff.2 f', rfl⟩
        have c := aux_lem_22682 (aux_sym_9054 _ _ k)
        have o : Y ⊆ {p ∈ AuxNs1671.aux_sym_94 D.aux_decl_417 μ₀ | ∀ f ∈ ({F} : Set _), f p = 0} := fun z i => ⟨aux_sym_840 y i, by rintro _ rfl; exact f1 z i⟩
        exact (ne_zero_of_complex_lem_74 c u fun h => f2 (((aux_sym_10871 _ (aux_sym_7613 k)).le ⟨v, (aux_lem_14402 c (mp.mem v) u w).1 h⟩).2 F rfl)).imp fun G g =>
          ⟨g.1, fun t h => g.2.1 t (aux_sym_2578 o h), g.2.2⟩
      · exact (ne_zero_of_complex_lem_74 (aux_lem_22682 (aux_sym_9054 _ _ aux_sym_8599)) u s).imp fun G g => ⟨g.1, fun t h => g.2.1 t (aux_sym_2578 (aux_sym_840 y) h), g.2.2⟩
  have aux_sym_1254 : ∀ Z, aux_sym_9078.F.aux_sym_223 X (aux_sym_4243 Θ) Z → ∃ δ, AuxNs200 D.aux_decl_417 μ₀ Γ δ (aux_decl_11 (AuxNs1671.aux_sym_94 D.aux_decl_417 μ₀) σ Z) := fun Z z =>
    (aux_exists_lem_57 no z).elim fun _ k => ⟨_, up _ _ k⟩
  refine fun V v => ⟨aux_sym_10871 V v ▸ aux_sym_1254 _ (sc V v), fun δ k => ?_⟩
  obtain ⟨f1, f2, aux_sym_2616⟩ := aux_sym_3750 _ _ (aux_sym_9054 _ _ k)
  have i := aux_sym_369 (X := AuxNs1671.aux_sym_94 D.aux_decl_417 μ₀) (τ := σ) (aux_sym_995 := aux_sym_9078.F.aux_sym_223 (AuxNs1671.aux_sym_94 D.aux_decl_417 μ₀) (AuxNs1671.aux_sym_4531 D.aux_decl_417 μ₀ Γ))
    (aux_sym_5458 := AuxNs1671.AuxNs5216 D.aux_decl_417 μ₀ Γ) (h_step_21961 := aux_sym_9078.F.aux_sym_223 X (aux_sym_4243 Θ)) (h_step_555 := aux_sym_1043) (S := aux_decl_279 X Θ σ (AuxNs1671.aux_sym_94 D.aux_decl_417 μ₀))
    (fun Z z => (aux_sym_1254 Z z).elim fun _ => aux_sym_7613) (fun Y y => ⟨_, sc Y y, aux_sym_2578 (aux_sym_840 y), aux_sym_10871 Y y⟩)
    (fun Z Z' z z' s h q u => let ⟨t, x, v, w⟩ := s u
      (aux_lem_14402 z' (mp.mem v) t w).2 (h ⟨v, (aux_lem_14402 z (mp.mem v) t w).1 u⟩).2) no.empty no.union
    (fun Y => ⟨fun y => ⟨_, mp.aux_sym_6591.1 Y y, aux_sym_2578 (sp Y y).1, (sp Y y).2.symm⟩, fun ⟨T, t1, t2, e⟩ => by
      obtain ⟨S, s, rfl⟩ := mp.aux_sym_6591.2 T t2 t1
      rwa [e, (sp S s).2]⟩)
    (mp.aux_sym_6591.1 _ ⟨⊤, fun _ _ _ _ => trivial, le_top, ⟨μ₀, aux_sym_5862.ge (mem_connectedComponentIn p)⟩, by rw [aux_sym_5862, hl _ (aux_sym_7613 aux_sym_8599)]⟩)
    (fun T t => (s0.1 T t).1) s0.2 (fx.fld_1254 _ _ _ no).2.2.2.1 (sc V v) (aux_sym_2578 (aux_sym_840 v))
  rw [aux_sym_10871 V v] at i
  have aux_sym_3409 : 65536 ≤ c' (c δ) + b := le_add_left aux_sym_1749
  have h : Fintype.card κ ≤ c' (c δ) + b := le_add_left aux_sym_1352
  have nb : (c' (c δ) + b + 2) ^ aux_sym_2730 (Fintype.card κ) ≤ aux_sym_4729.A 1 (c' (c δ) + b) := (aux_sym_10407 aux_sym_3409 (Le.pow (Le.add (Le.aux_decl_256 le_rfl) Le.aux_sym_373)
    (Le.mul (Le.pow Le.aux_sym_373 (Le.mul (Le.add (Le.aux_decl_256 h) Le.aux_sym_373) (Le.add (Le.aux_decl_256 h) Le.aux_sym_373))) (Le.pow (Le.add (Le.aux_decl_256 h) Le.aux_sym_373)
      Le.aux_sym_373)))).trans (aux_le_lem_10503 (by omega) (by omega))
  refine ⟨(f1.image _).subset i, (ncard_le_ncard i (f1.image _)).trans ((ncard_image_le f1).trans (f2.trans
    (((Nat.le_add_right _ b).trans (lt_ack_right 6 _).le).trans (le _)))), fun Y y => ?_⟩
  obtain ⟨W, u, rfl⟩ := i y
  exact ⟨_, up _ W (aux_sym_3433 (aux_sym_1960 fx aux_sym_5355 u.1 (by omega) (AuxNs893.A.AuxNs6861.mono (aux_sym_2616 W u) (by omega))) nb), ⟨y.1, subset_rfl⟩, fun _ v _ => v.2⟩
end AuxNs5875.aux_sym_8303
