import Proofs.NumberField.NumberFieldMatrixFinrank28
import Proofs.Matrix.MatrixDetRingHomExists
import Proofs.Scheme.SchemeRingHomAlgHomLe2
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Matrix aux_sym_3085.P.AuxNs1038 in
open aux_sym_4240.aux_sym_7528 (AuxStruct232 aux_sym_4629) in
theorem aux_sym_3085.P.aux_sym_1346 (aux_sym_1184 : aux_sym_3085.auxDef_13933) (aux_sym_1707 : aux_sym_3085.complexDef_511) : aux_sym_3085.auxDef_3961 := by
  intro K _ A m c e
  obtain ⟨y, hy⟩ := (aux_sym_1184 K A m c).1
  obtain ⟨Ω₀, j₀, t₀⟩ := aux_sym_4240.aux_sym_7528.aux_exists_lem_329 (g := A.dim) (aux_sym_7835 A) e rfl
  obtain ⟨U, t, u, N₀, x, -⟩ := t₀.exp
  let mem : AuxStruct232 (aux_sym_7835 A) e → Fin m → Prop := fun P j => ⊤ ≤ P.aux_decl_92 ⁻¹ᵁ c.U j
  let val : AuxStruct232 (aux_sym_7835 A) e → Fin m → Fin m → ℂ := fun P j i => AuxNs372.ev P.aux_decl_92 (c.U j) (c.s j i)
  have h0 : ∀ P, ∃ j, mem P j := fun P => aux_sym_5928 P.aux_decl_92 c.U c.cover
  have h1 : ∀ P j, mem P j → val P j j = 1 := fun P j p => (congrArg (AuxNs372.ev P.aux_decl_92 (c.U j)) (c.self j)).trans (aux_sym_5830 P.aux_decl_92 _ p)
  have h2 : ∀ P j i, mem P j → val P j i ≠ 0 → mem P i := fun P j i p n => aux_sym_2598 P.aux_decl_92 p (c.s j i) n (c.inf i j)
  have h3 : ∀ P i j k, mem P i → mem P j → val P j k = val P j i * val P i k := fun P i j k p q =>
    c.mul ℂ (e.comp (algebraMap K Q)) P i j k p q
  have h4 : ∀ P P' j, mem P j → mem P' j → (∀ i, val P j i = val P' j i) → P = P' := fun P P' j p q h =>
    c.inj ℂ (e.comp (algebraMap K Q)) P P' j p q h
  obtain ⟨Ω, N, n, j, Λ, H, ϑ, sg, dt, n0, hj, aux_sym_5336, aux_sym_5555, hΛ, lt, pr, aux_sym_6746, t1, t2, aux_sym_9222, aux_sym_8421⟩ :=
    tor aux_sym_1707 u (AuxNs372.aux_lem_14224 K (aux_sym_7835 A) U t _ u x) mem val h0 h1 h2 h3 h4 fun j i => x.aux_sym_5811 (c.U j) (c.s j i)
  let ι : AuxStruct92 A →+ AuxStruct232 (aux_sym_7835 A) e := AuxNs372.aux_sym_3628.map (aux_sym_7835 A) e rfl
  obtain ⟨G, hG⟩ := aux_sym_3407 u N ι
  refine ⟨y, Ω, j, Λ, G, hy, ⟨rfl, sg, ⟨aux_sym_5336, n, n0, aux_sym_5555⟩, U, t, u, N, x, dt, hj⟩, ⟨fun a => ?_, fun a P => ?_⟩,
    ⟨lt, pr, fun a => ?_, ⟨fun z => ?_, fun a h => ?_⟩, fun z n n0 h => ?_⟩, H, ϑ, aux_sym_6746, t1, t2, fun z P h => ?_, aux_sym_9222, fun z κ η h => ?_⟩
  · rw [hΛ, hj]
  · rw [hG, hj]
  · obtain ⟨w, hw⟩ := x.surj (ι a)
    obtain ⟨z, rfl⟩ := aux_sym_625 dt w
    exact ⟨z, (hG z a).2 hw⟩
  · rw [hG, hΛ, map_zero]
  · rw [hG, mulVec_zero, map_zero] at h
    exact AuxNs372.injective_of_ring_hom_lem_3 (aux_sym_7835 A) e rfl (h.symm.trans (map_zero ι).symm)
  · obtain ⟨P, hP⟩ := aux_decl_209 (u (N *ᵥ z)) fun σ k => aux_sym_4240.aux_sym_7528.eq_of_complex_lem_981 k (aux_lem_10766 u N n0 ((hΛ _).1 h))
    exact ⟨P, (hG z P).2 hP.symm⟩
  · obtain ⟨i, p, q⟩ := hy P
    obtain ⟨p1, p2⟩ := aux_sym_970 (aux_sym_7835 A) e rfl P (U := c.U i) p
    have h5 := aux_sym_8421 z i
    rw [(hG z P).1 h] at h5
    obtain ⟨κ, -, r⟩ := h5 p1
    refine ⟨κ, r.trans (congrArg (κ • ·) (funext fun l => ?_))⟩
    exact (p2 (c.s i l)).trans (congrArg e (congrFun q l).symm)
  · obtain ⟨i, p⟩ := h0 (u (N *ᵥ z))
    obtain ⟨a, ha, r⟩ := aux_sym_8421 z i p
    obtain ⟨P, hP⟩ := aux_decl_209 (u (N *ᵥ z)) fun σ k => by
      have q : mem (aux_sym_4629 (aux_sym_7835 A) (fun z _ => k z) (u (N *ᵥ z))) i ∧ ∀ s, AuxNs372.ev (aux_sym_4629 (aux_sym_7835 A) (fun z _ => k z) (u (N *ᵥ z))).aux_decl_92 (c.U i) s =
          (σ : ℂ →+* ℂ) (AuxNs372.ev (u (N *ᵥ z)).aux_decl_92 (c.U i) s) := aux_sym_970 (aux_sym_7835 A) (σ : ℂ →+* ℂ) _ (u (N *ᵥ z)) (U := c.U i) p
      exact h4 _ _ i q.1 p fun l => (q.2 (c.s i l)).trans (aux_sym_35 e (σ : ℂ →+* ℂ) k ha (h1 _ i p) (r.symm.trans h) l)
    exact ⟨P, (hG z P).2 hP.symm⟩
