import Proofs.MvPolynomial.MvpolyMatrixDet56
import Proofs.MvPolynomial.MvpolyPolyMatrixEq29
set_option autoImplicit false

open MvPolynomial aux_sym_4033 aux_sym_4033.aux_sym_7037
open Filter hiding map
namespace aux_sym_7646.E
open aux_sym_10357

theorem aux_sym_10357.aux_decl_21 (o : AuxStruct3) (wd : mvpolyEventuallyFilterDef_2) (aux_sym_3081 : ringHomEventuallyFilterDef) {s N n d a b T : ℕ} (y : Fin T → ℂ) (G : Fin (s + 1) → aux_sym_123 N (Subfield.closure (Set.range y)))
    (hG : ∀ j, (G j).IsHomogeneous d) (hn : n + 1 ≤ N) (g : AuxNs2921 n d a b (aux_sym_3187 G)) : ∃ k, auxDef_6866 n a b k (aux_sym_10091 (algebraMap _ ℂ) G) y := by
  have aux_sym_9054 := fun T f => den y (T := T) f
  generalize Subfield.closure (Set.range y) = K at G hG g aux_sym_9054
  obtain ⟨-, -, aux_sym_838, aux_sym_2364, -⟩ := o.aux_sym_3187 s N d K G hG
  obtain ⟨α, hα⟩ := ne_zero_iff.1 g.ne
  have ge : gen G = gen (aux_sym_6351 d (aux_sym_3187 G)) := le_antisymm
    (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => Submodule.span_subset_span K _ _ ((Submodule.smul_mem_iff _ hα).1 (aux_sym_2364 α j))))
    (Ideal.span_le.2 (Set.range_subset_iff.2 fun β => Submodule.span_subset_span K _ _ (aux_sym_838 β)))
  obtain ⟨⟨-, aux_sym_10448, aux_sym_741⟩, sp, -⟩ := g.nice
  rw [← ge] at aux_sym_741 sp
  obtain ⟨T₁, e', γ, f₁, h₁⟩ := aux_sym_3081 N n d a b K _ G hn ⟨hG, (o.smooth N _ K _ _ _ G 1 (ge.trans (o.move N K _ 1).1.symm)).2 aux_sym_10448, aux_sym_741⟩
  obtain ⟨P, P', pp, on⟩ := aux_decl_33 (S := {x | aux_sym_7508 (gen G) (algebraMap K (AlgebraicClosure K)) x}) (sp _ _)
  obtain ⟨ψ⟩ : Nonempty (AlgebraicClosure K →ₐ[K] ℂ) := ⟨IsAlgClosed.lift⟩
  choose S aux_sym_5059 hS using fun t : AlgebraicClosure K => aux_sym_176 ((Algebra.IsIntegral.isIntegral (R := K) t).map ψ)
  have fin : (T₁ ∪ ⋃ u : Fin N × Fin N, S (P u.1 u.2) ∪ S (P' u.1 u.2)).Finite := f₁.union (Set.finite_iUnion fun u => (aux_sym_5059 _).union (aux_sym_5059 _))
  obtain ⟨U, u0, hU⟩ := aux_sym_9054 _ fin
  obtain ⟨k, ⟨⟨aux_sym_5336, aux_sym_5555⟩, aux_sym_3657, aux_sym_9236⟩, aux_sym_4183⟩ := (((h₁.and (eventually_ge_atTop e')).and ((wd _ U 0).2.1.and ((eventually_all_finite fin).2 fun t m =>
    (hU t m).elim fun Q q => (wd _ Q 0).2.1.mono fun k w => (⟨Q, w, q⟩ : aux_sym_7037.Val k y (aeval y U * t))))).and
      (eventually_all.2 fun u : Fin N × Fin N => (hS (P u.1 u.2)).and (hS (P' u.1 u.2)))).exists
  refine ⟨k, _, u0, ⟨U, aux_sym_3657, rfl⟩, ⟨e', aux_sym_5555, _, aux_sym_5336 ℂ _ _ (Set.image_subset_iff.2 fun t m => aux_sym_9236 t (.inl m))⟩, P.map ψ, P'.map ψ,
    by rw [← Matrix.map_mul, pp, Matrix.map_one _ (map_zero ψ) (map_one ψ)], fun i => ⟨fun j => ?_, fun j => ⟨?_, ?_⟩⟩⟩
  · exact (eval_map _ _ _).trans ((comp_aeval_apply (P i) ψ (G j)).symm.trans ((congrArg ψ ((on i).2 _ (Ideal.subset_span ⟨j, rfl⟩))).trans (map_zero ψ)))
  · exact (aux_sym_4183 (i, j)).1.imp fun c h => ⟨fun l => (h.1 l).elim fun t m => m.2 ▸ aux_sym_9236 t (.inr (Set.mem_iUnion.2 ⟨(i, j), .inl m.1⟩)), h.2⟩
  · exact (aux_sym_4183 (i, j)).2.imp fun c h => ⟨fun l => (h.1 l).elim fun t m => m.2 ▸ aux_sym_9236 t (.inr (Set.mem_iUnion.2 ⟨(i, j), .inr m.1⟩)), h.2⟩

theorem aux_sym_10357.aux_decl_44 {N T d : ℕ} {J : Type} (y : Fin T → ℂ) (G : J → aux_sym_123 N ℂ) (im : ∀ j, AuxStruct101 (aux_sym_6188 y) d (G j)) :
    ∃ G₀ : J → aux_sym_123 N (Subfield.closure (Set.range y)), aux_sym_10091 (algebraMap _ ℂ) G₀ = G := by
  have : ∀ j, G j ∈ Set.range (map (algebraMap (Subfield.closure (Set.range y)) ℂ)) := fun j => mem_range_map_iff_coeffs_subset.2 fun c m => by
    obtain ⟨α, -, q⟩ := mem_coeffs_iff.1 m
    have z := (im j).2 α
    rw [← q] at z
    refine ⟨⟨c, z.elim (fun z => ?_) fun z => Subfield.subset_closure z⟩, rfl⟩
    rw [z]
    exact zero_mem _
  choose G₀ h using this
  exact ⟨G₀, _root_.funext h⟩

theorem aux_sym_10357.aux_sym_3431 (o : AuxStruct3) (wd : mvpolyEventuallyFilterDef_2) (gi : complexDef_376) (aux_sym_3081 : ringHomEventuallyFilterDef) {s N n d a b T : ℕ} (y : Fin T → ℂ) (G : Fin (s + 1) → aux_sym_123 N ℂ)
    (ap : ∀ e, aux_sym_49 n d a b e G) (im : ∀ j, AuxStruct101 (aux_sym_6188 y) d (G j)) : ∃ k, auxDef_6866 n a b k G y := by
  obtain ⟨⟨-, hn⟩, ho, -⟩ := ap 0
  have g := (gi s N n d a b G ho).2 ap
  obtain ⟨G₀, e⟩ := aux_decl_44 y G im
  have hG : ∀ j, (G₀ j).IsHomogeneous d := fun j => IsHomogeneous.of_map (algebraMap _ ℂ).injective (by
    have := ho j
    rw [← e] at this
    exact this)
  have p := (o.aux_sym_3187 s N d _ G₀ hG).2.2.2.2.2.2.1 ℂ (algebraMap _ ℂ)
  rw [e] at p
  rw [← p] at g
  rw [← e]
  exact aux_decl_21 o wd aux_sym_3081 y G₀ hG hn (((o.fld_484 s N n d a b _ (aux_sym_3187 G₀)).2 ℂ _).1 g)

theorem aux_lem_3546 : AuxStruct3 → AuxStruct338 → complexDef_376 → ringHomEventuallyFilterDef → AuxNs416 auxDef_12402 := by
  intro o e gi aux_sym_3081 D
  unfold auxDef_12402
  rcases Classical.em (∀ e, aux_sym_49 D.n D.d D.a D.b e D.G) with ap | ap
  · rcases Classical.em (∀ j, AuxStruct101 (aux_sym_6188 D.y) D.d (D.G j)) with im | im
    · obtain ⟨k, h⟩ := aux_sym_3431 o e.fld_641 gi aux_sym_3081 D.y D.G ap im
      exact ⟨k, fun _ _ _ => h⟩
    · exact ⟨0, fun _ _ q => absurd q im⟩
  · obtain ⟨k, h⟩ := not_forall.1 ap
    exact ⟨k, fun _ q => absurd (q k le_rfl) h⟩

end aux_sym_7646.E
