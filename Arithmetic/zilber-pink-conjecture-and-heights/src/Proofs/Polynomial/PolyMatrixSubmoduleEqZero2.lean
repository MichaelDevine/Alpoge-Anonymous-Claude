import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe28
import Proofs.IntermediateField.IntermediateFieldPolyMatrixEq12

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_5021.PolyMatrixNs19
open aux_sym_6671 aux_sym_6671.LT.A Matrix aux_sym_4729.AuxNs924
variable {F G : Sc} {R : ℕ} {σ τ ι : Type} [Fintype σ] {M : ι → Matrix τ σ ℂ} {x : σ → ℂ}
theorem aux_decl_255 (lin : aux_sym_556 F) (b : aux_sym_6058 R) (c : Fintype.card σ ≤ R) (m : ∀ a, aux_sym_10453 R (M a)) (e : ∀ a, M a *ᵥ x = 0) :
    x ∈ Submodule.span ℂ {y | (∀ a, M a *ᵥ y = 0) ∧ aux_sym_8288 (F R) y} := by
  refine Submodule.span_mono ?_ (((lin R σ (ι × τ) (of fun p => M p.1 p.2) 0 ⊤ b c
    (fun p => m p.1 p.2) fun _ => aux_sym_738 (aux_sym_6691 b)).1 fun _ => ⟨trivial, fun _ => trivial⟩).1 x (funext fun p => congrFun (e p.1) p.2))
  exact fun _ h => ⟨fun a => funext fun i => congrFun h.1 (a, i), h.2.1⟩
theorem aux_sym_1952 (lin : aux_sym_556 F) (b : aux_sym_6058 R) (c : Fintype.card σ ≤ R) (m : ∀ a, aux_sym_10453 R (M a)) (v : ∀ a, aux_sym_8288 R (M a *ᵥ x))
    (u : ∀ y, (∀ a, M a *ᵥ y = 0) → y = 0) : aux_sym_8288 (F R) x := by
  obtain ⟨y, e, s, -⟩ := ((lin R σ (ι × τ) (of fun p => M p.1 p.2) (fun p => (M p.1 *ᵥ x) p.2) ⊤ b c
    (fun p => m p.1 p.2) fun p => v p.1 p.2).1 fun _ => ⟨trivial, fun _ => trivial⟩).2 x rfl
  rwa [sub_eq_zero.1 (u (x - y) fun a => (mulVec_sub _ _ _).trans (sub_eq_zero.2 (funext fun i => (congrFun e (a, i)).symm)))]
theorem ext (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (h : aux_sym_10637 F G) (lin : aux_sym_556 F) (bas : auxDef_3558 F) (aux_sym_6199 : auxDef_10206 F) : auxDef_10730 G := fun D E' r A P R s _ sp E cm le sf => by
  obtain ⟨s, aux_sym_4960⟩ := aux_iff_lem_965.1 s
  have g := h.1
  have b := aux_sym_3013 g s.1
  have u : ∀ k, R ≤ F^[k] R := fun k => up g R 0 k
  have c : ∀ k, Fintype.card (Fin D.n) ≤ F^[k] R := fun k => (Fintype.card_fin _).trans_le (s.2.1.trans (u k))
  have t : AuxNs2322 D.L E A P.e P.f P.c := { aux_sym_9805 P with aux_sym_5495 := fun i k => le ((aux_sym_9805 P).aux_sym_5495 i k), aux_sym_2417 := fun i k => le ((aux_sym_9805 P).aux_sym_2417 i k) }
  obtain ⟨π, p1, p2, aux_sym_838, aux_sym_2364, aux_sym_7726⟩ := aux_sym_3763 D.mem P t cm
  obtain ⟨θ, h_step_28617, ⟨Q, q0, aux_sym_1323, q⟩, aux_sym_517, h_step_41897, h_step_18029, T, -, T1, aux_sym_1183⟩ := ((aux_sym_6199 R E s.1 sf).2.2.2.2 cm).2.2
  obtain ⟨a, a'⟩ := aux_sym_1104 D.mem p1 p2 aux_sym_838
  have aux_sym_2110 : ∀ i, aux_sym_8288 R (Sum.elim P.e P.f i) ∧ π (Sum.elim P.e P.f i) = Sum.elim P.e P.f i :=
    Sum.forall.2 ⟨fun i => ⟨(sp.2 i).1, p2 _ (aux_mem_lem_1976 i)⟩, fun i => ⟨(sp.2 i).2, p2 _ (aux_mem_lem_1644 i)⟩⟩
  have h_step_33640 : ∀ x, aux_sym_8288 R x → aux_sym_8288 (F^[5] R) (π x) := fun x v =>
    aux_sym_1952 (F := F) (M := fun v : {v // aux_sym_8288 (F^[2] R) v ∧ aux_sym_8288 (F^[2] R) (π v)} => ad D.L ℂ v.1) lin (b 4) (c 4)
      (fun w => (aux_sym_8405 g (s.mono (u 2)) w.2.1).mono (up g R 3 4))
      (fun w => (congrArg (aux_sym_8288 _) (a w.1 x)).mpr (aux_lem_1749 (F := F) g (s.mono (u 2)) w.2.2 (v.mono (u 2)))) fun y k => eq_zero_of_complex_lem_170 D.mem fun z => by
        have aux_sym_3129 : π y = 0 := (a' y).1 fun i => k ⟨_, (aux_sym_2110 i).1.mono (u 2), (aux_sym_2110 i).2.symm ▸ (aux_sym_2110 i).1.mono (u 2)⟩
        have aux_sym_3055 : z - π z ∈ Submodule.span ℂ {y | (∀ i, ad D.L ℂ (Sum.elim P.e P.f i) *ᵥ y = 0) ∧ aux_sym_8288 (F^[2] R) y} :=
          aux_decl_255 (F := F) lin (b 1) (c 1) (fun i => aux_sym_8405 (F := F) g s (aux_sym_2110 i).1) ((a' _).2 (by rw [map_sub, p2 _ (p1 z), sub_self]))
        have aux_sym_2416 : B D.L y (z - π z) = 0 := (Submodule.span_le (p := LinearMap.ker (B D.L y))).2 (fun w m => (aux_sym_144 _ _).trans (neg_eq_zero.2
          (k ⟨w, m.2, by rw [(a' w).1 m.1]; exact fun _ => aux_sym_738 (aux_sym_6691 (b 2))⟩))) aux_sym_3055
        rwa [map_sub, a, aux_sym_3129, map_zero, LinearMap.zero_apply, sub_zero] at aux_sym_2416
  obtain ⟨n, h_step_30105, β, sβ⟩ := bas _ _ (LT.A.aux_sym_9917 π θ (F R)) (b 7) (c 7) (by
    rintro _ ⟨k, l, j, rfl⟩ i
    refine aux_lem_2683 (F := F) g (b 6) ?_ (aux_sym_8505 (h_step_33640 _ (aux_lem_11772 s.1 j) i) (up g R 5 6))
    have := prod_mem_of_finset_lem_21 (s := Finset.range k) (f := fun _ => θ) g (b 1) ((Finset.card_range k).trans_le l) fun _ _ => ⟨Q, q0, aux_sym_1323, q⟩
    rw [Finset.prod_const, Finset.card_range] at this
    exact aux_sym_8505 this (up g R 2 6))
  obtain ⟨L, φ, Θ, ι, ⟨e1, e2, aux_sym_7858, aux_sym_755, aux_sym_6595⟩, em, pt, aux_sym_7584, P', f1, f2, aux_sym_2616, aux_sym_9157⟩ := matrix_submodule_eq_zero_of_poly_lem a2 D.mem P cm t p1 p2 aux_sym_838 aux_sym_2364 aux_sym_7726 h_step_28617 aux_sym_517 h_step_41897 h_step_18029 T1 aux_sym_1183
    ((Polynomial.natDegree_le_of_dvd (minpoly.isIntegrallyClosed_dvd aux_sym_517 q.2) q0).trans aux_sym_1323) β
  have h_step_32426 : aux_sym_10453 (F^[8] R) Θ := fun i j => e1 i j ▸ sβ j i
  have aux_sym_10448 : ∀ v, (∀ ρ, aux_sym_8288 (F^[10] R) (Θ *ᵥ S ρ v)) → aux_sym_8288 (F^[11] R) v := fun v k =>
    aux_sym_1952 (F := F) (M := fun ρ : aux_sym_5908 => Θ.map ρ.symm) lin (b 10) ((Fintype.card_fin _).trans_le (h_step_30105.trans (up g R 8 10)))
      (fun ρ => (h_step_32426.map ρ.symm.toRingHom).mono (up g R 8 10))
      (fun ρ i => by rw [← aux_eq_lem_4070 ρ v, ← eq_of_matrix_complex_lem_243]; exact aux_sym_2284 ρ.symm.toRingHom (k ρ i))
      fun y k => e2 y fun ρ => by_contra fun d => aux_ne_zero_lem_852 (σ := ρ.symm) d (by rw [eq_of_matrix_complex_lem_243, aux_eq_lem_4070, k])
  have s1 : ∀ {k} (ρ : aux_sym_5908) (j : Fin k), S ρ (Pi.single j 1) = Pi.single j 1 := fun ρ j => aux_eq_lem_14325 j ▸ aux_eq_lem_9132 ρ _
  have aux_sym_2279 := (Int.castRingHom ℂ).injective_int
  have h_step_47868 : aux_sym_10453 (F^[11] R) φ := fun i j => aux_sym_7484 (Int.castRingHom ℂ) aux_sym_2279 (by
    have := aux_sym_10448 (aux_sym_10798 φ *ᵥ Pi.single j 1) (fun ρ => by rw [aux_sym_755, s1]; exact (h_step_33640 _ (aux_lem_11772 s.1 j)).mono (up g R 5 10)) i
    rwa [mulVec_single_one] at this)
  have sι : ∀ x, aux_sym_8288 R x → aux_sym_8288 (G R) (ι x) := fun x v => (aux_sym_10448 _ fun ρ => by
    rw [aux_sym_6595]
    split_ifs
    exacts [(h_step_33640 _ fun i => aux_sym_2284 ρ.toRingHom (v i)).mono (up g R 5 10), fun _ => aux_sym_738 (aux_sym_6691 (b 10))]).mono (h.aux_sym_333 R 11)
  have sc : ∀ i k j, aux_sym_1701 (F^[11] R) (L.c i k j : ℂ) := fun i k j => by
    have := aux_sym_10448 (B L (Pi.single i 1) (Pi.single j 1)) (fun ρ => by
      rw [aux_sym_7858, s1, s1, mulVec_single_one, mulVec_single_one]
      exact aux_lem_1749 (F := F) g (s.mono (u 8)) (h_step_32426 · i) (h_step_32426 · j)) k
    simpa [complex_eq_lem_416, ad, Pi.single_apply] using this
  refine ⟨⟨n, L, _, pt⟩, φ, aux_iff_lem_965.2 ⟨aux_sym_9112.mono (h.aux_sym_333 R 11) ⟨b 11, h_step_30105.trans (up g R 8 11), fun i k j => aux_le_lem_3384 (aux_sym_7484 (Int.castRingHom ℂ) aux_sym_2279 (sc i k j))⟩,
    (of_matrix_card_lem_8 g (b 11) (c 11) (h_step_47868.map (Int.castRingHom ℝ)) (aux_sym_4960.mono (u 11))).mono (h.aux_sym_333 R 12)⟩, h_step_47868.mono (h.aux_sym_333 R 11), em, rfl,
    aux_sym_7584.trans (Submodule.span_mono ?_), P', f1, f2, sf.mono (h.aux_sym_333 R 0), fun i => ?_⟩
  · exact fun _ ⟨ω, x, p, q⟩ => ⟨ω, p, x, q⟩
  rw [aux_sym_2616, aux_sym_9157]
  exact (sp.2 i).imp (sι _) (sι _)
end aux_sym_4729.aux_sym_5021.PolyMatrixNs19
