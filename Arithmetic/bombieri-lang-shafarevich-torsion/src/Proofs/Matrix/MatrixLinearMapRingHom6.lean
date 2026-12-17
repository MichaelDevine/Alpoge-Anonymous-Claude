import Proofs.NumberField.NumberFieldFinrankLinearMap
import Proofs.Scheme.SchemeNumberFieldMatrix5
import Proofs.Topology.RingHomComplexContinuousNeZero
import Proofs.Matrix.MatrixComplexNorm5
import Proofs.Matrix.MatrixRingHomComplex4
set_option autoImplicit false

open AuxNs1944 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 aux_sym_4240 aux_sym_4240.aux_sym_7528 Matrix aux_sym_3085.P.AuxNs6227 in
open aux_sym_5167.aux_sym_6953.AuxNs108 (auxDef_8468) in
open AuxNs4304.AuxNs108 (matrixComplexDef_130) in
theorem aux_sym_3085.P.snd (aux_sym_1707 : aux_sym_3085.complexDef_511) (aux_sym_3592 : aux_sym_3085.algHomDef_233) (aux_sym_7358 : aux_sym_3085.auxDef_12607) (aux_sym_6944 : aux_sym_3085.auxDef_12274) : aux_sym_3085.auxDef_12220 := by
  intro K _ A m c s
  have aux_sym_8799 := s.aux_sym_5355.sg
  have h_step_13820 := s.emb.tr.sg
  obtain ⟨Λ, hΛ, aux_sym_4982⟩ := ring_hom_complex_iff_lem_7 aux_sym_8799
  obtain ⟨P, hP⟩ := aux_sym_8799.aux_lem_29120
  obtain ⟨P₀, hP₀⟩ := AuxNs292.aux_sym_68 h_step_13820
  have on : ∀ z, ∃ b, aux_sym_5201 s.W b = z := hP ▸ P.surjective
  have ad : ∀ a b, aux_sym_5201 s.W (a + b) = aux_sym_5201 s.W a + aux_sym_5201 s.W b := hP ▸ map_add P
  have aux_sym_6682 : ∀ a b, aux_sym_5201 s.W (a - b) = aux_sym_5201 s.W a - aux_sym_5201 s.W b := hP ▸ map_sub P
  have aux_sym_4713 : ∀ a b : aux_sym_9092 (Fin (8 * A.dim)), aux_sym_152 (a - b) = aux_sym_152 a - aux_sym_152 b := map_sub (AuxNs292.aux_sym_1168 _)
  have hD : Dense (Set.range fun a => aux_sym_5201 s.W (aux_sym_152 a)) := hP ▸ P.surjective.denseRange.comp (RingHomComplexNs.den _) P.continuous
  obtain ⟨aux_sym_6248, Θ, h_step_12166, h_step_20278, h_step_27277, hΘ⟩ := aux_sym_389 aux_sym_1707 c s.emb.tr
  obtain ⟨ψ, h1, h2, -⟩ := aux_sym_7358 K A m c s
  obtain ⟨a, sh⟩ := s.aux_sym_4519
  obtain ⟨χ, hχ, h_step_49634⟩ := aux_sym_113 (P₀.toLinearMap.toAddMonoidHom.comp (AuxNs292.aux_sym_1168 _).toAddMonoidHom) (fun b => aux_sym_5201 s.W (aux_sym_152 b)) s.φ
    (fun i => (s.un.iso.lin i).imp fun N o b => (hP₀ _).symm.trans (o b)) ((0 : Fin 4).natAdd 4) (fun j : Fin 4 => j.castAdd 4) (a 0)
  obtain ⟨X, N, x1, aux_sym_9368⟩ := AuxNs6227.ext aux_sym_8799 h_step_13820 (f := χ) (h_step_49634.imp fun N o b => (hP₀ _).trans (o b))
  obtain ⟨Y, N', aux_sym_2778, y2⟩ := AuxNs6227.ext h_step_13820 aux_sym_8799 (h1 4).1.1
  have aux_sym_797 : ∀ v, X (Y v) = v := AuxNs292.den (X ∘ₗ Y) .id fun v => by
    obtain ⟨b, hb⟩ := s.un.aux_sym_1139 (Pi.single 4 v)
    have e := h2 b
    simp only [hb] at e
    rw [AuxNs6227.aux_sym_62] at e
    show X (Y (aux_sym_152 v)) = aux_sym_152 v
    rw [aux_sym_2778, x1, ← e, hχ]
    simp only [hb]
    rw [aux_decl_324]
  have jx : ∀ b, s.j (X (aux_sym_152 b)) = AuxNs372.aux_sym_3628.map (aux_sym_7835 A) s.e rfl (s.π (χ b)) := fun b => by rw [x1, s.aux_sym_5420]
  have aux_sym_4128 : ∀ b ∈ aux_sym_5109 _, s.j (X b) = 0 := fun b o => by
    obtain ⟨b, rfl⟩ := AuxNs292.aux_lem_127 o
    rw [jx, hχ, AddMonoidHom.mem_ker.1 ((sh b).1 (AuxNs292.aux_decl_292.1 o) 0).2, map_zero]
  have aux_sym_10871 : ∀ v, s.j v = 0 → Y v ∈ aux_sym_5109 _ := fun v o => by
    obtain ⟨b, rfl⟩ := AuxNs292.aux_lem_127 (s.emb.tr.ker.1 o)
    rw [aux_sym_2778]
    exact AuxNs292.aux_decl_292.2 ((h1 4).1.2 b (AuxNs372.injective_of_ring_hom_lem_3 (aux_sym_7835 A) s.e rfl ((s.aux_sym_5420 b).trans (o.trans (map_zero _).symm))))
  choose aux_sym_4565 hl using aux_sym_6248
  refine ⟨X, fun a => Y (aux_sym_4565 a), fun a => (congrArg s.j (aux_sym_797 _)).trans (hl a), fun v => ⟨Y v, aux_sym_797 v⟩, fun σ fx => ?_⟩
  obtain ⟨γ, hγ⟩ := aux_sym_81 s.k s.e fx
  have k : ∀ z ∈ K, σ (s.e z) = s.e z := fun z o => fx ⟨z, s.le o⟩
  have v1 : ∀ b b', aux_sym_2788 σ (AuxNs2092.K.aux_sym_317 4 s.W b) (AuxNs2092.K.aux_sym_317 4 s.W b') ↔ aux_sym_2788 σ (aux_sym_7047 4 s.W (aux_sym_5201 s.W b)) (aux_sym_7047 4 s.W (aux_sym_5201 s.W b')) := fun b b' => by
    rw [aux_sym_8799.aux_eq_lem_3278, aux_sym_8799.aux_eq_lem_3278]
    exact aux_sym_372 (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have lv : matrixComplexDef_130 s.W = AuxNs2092.K.aux_sym_317 4 s.W := funext fun b => funext fun i => AuxNs4304.aux_lem_22775 aux_sym_8799.1 4 _ i
  have v2 : ∀ b b', auxDef_8468 (matrixComplexDef_130 s.W) σ b b' ↔ aux_sym_2788 σ (aux_sym_7047 4 s.W (aux_sym_5201 s.W b)) (aux_sym_7047 4 s.W (aux_sym_5201 s.W b')) := fun b b' => by
    rw [lv]
    exact v1 b b'
  have v3 : ∀ b b', aux_sym_5591 (aux_sym_10744 4 s.ε s.θ b') (γ ∘ aux_sym_10744 4 s.ε s.θ b) → aux_sym_2788 σ (aux_sym_7047 4 s.W (aux_sym_5201 s.W (aux_sym_152 b))) (aux_sym_7047 4 s.W (aux_sym_5201 s.W (aux_sym_152 b'))) := fun b b' o => by
    have e : ∀ b, AuxNs2092.K.aux_sym_317 4 s.W (aux_sym_152 b) = s.κ • (s.e ∘ aux_sym_10744 4 s.ε s.θ b) := fun b => funext (aux_sym_4240.aux_sym_2264.aux_eq_lem_931 s.aux_sym_5355 b)
    have h_step_15108 : s.κ ≠ 0 := left_ne_zero_of_smul ((e b).symm.trans_ne ((aux_lem_33308 aux_sym_8799).ne _))
    rw [← v1, e, e, aux_sym_372 h_step_15108 h_step_15108]
    exact aux_sym_299 hγ o
  have tor : ∀ n : ℕ, n ≠ 0 → ∃ U : aux_sym_9092 (Fin (8 * A.dim)) →ₗ[ℚ] aux_sym_9092 (Fin (8 * A.dim)), ∀ b, n • b ∈ AuxStruct291 _ →
      aux_sym_2788 σ (aux_sym_7047 4 s.W (aux_sym_5201 s.W (aux_sym_152 b))) (aux_sym_7047 4 s.W (aux_sym_5201 s.W (aux_sym_152 (U b)))) ∧ aux_sym_3085.aux_sym_7594 s.le γ • s.π (χ b) = s.π (χ (U b)) := fun n n0 => by
    obtain ⟨U, u1, aux_sym_8753, aux_sym_10939⟩ := s.law γ n n0
    refine ⟨U, fun b o => ⟨v3 _ _ ⟨1, one_ne_zero, ((aux_sym_3592 _ _ _ _ _ _ s.aux_sym_5355 s.k fun t n n0 => (s.law t n n0).imp fun _ q => ⟨q.1, q.2.1, trivial⟩).2 γ n U _ n0 u1 aux_sym_8753 o).symm.trans
      (one_smul _ _).symm⟩, ?_⟩⟩
    rw [hχ, hχ]
    exact aux_decl_23 s.π (AddMonoidHom.mk' (fun P : AuxStruct92 A => aux_sym_3085.aux_sym_7594 s.le γ • P) (smul_add _)) (a 0) (aux_sym_10939 b o _) fun j => aux_sym_10939 b o _
  have g1 : AuxStruct77 Λ fun z => Θ (N *ᵥ z) := ⟨h_step_12166.comp (aux_lem_27881 N), fun _ => h_step_20278 _, fun z l o => by
    obtain ⟨z, rfl⟩ := on z
    obtain ⟨l, rfl⟩ := on l
    show ∃ c : ℂ, Θ (N *ᵥ _) = c • Θ (N *ᵥ _)
    rw [← ad, ← aux_sym_9368, ← aux_sym_9368]
    exact h_step_27277 _ _ (by rw [map_add, map_add, aux_sym_4128 l ((hΛ l).1 o), add_zero])⟩
  have g2 : AuxStruct77 Λ fun z => aux_sym_7047 4 s.W (N' *ᵥ (N *ᵥ z)) := ⟨aux_sym_4982.diff.comp ((aux_lem_27881 N').comp (aux_lem_27881 N)), fun _ => aux_sym_4982.ne _, fun z l o => (aux_sym_4982.inj _ _).2 (by
    obtain ⟨l, rfl⟩ := on l
    rw [mulVec_add, mulVec_add, add_sub_cancel_left, ← aux_sym_9368, ← y2]
    exact (hΛ _).2 (aux_sym_10871 _ (aux_sym_4128 l ((hΛ l).1 o))))⟩
  have aux_sym_5336 := aux_sym_110 (σ := σ) (aux_sym_9845 aux_sym_4982) aux_sym_4982.diff aux_sym_4982.ne aux_sym_4982.inj hD g1 g1 (by
    rintro _ ⟨b, rfl⟩
    obtain ⟨n, n0, o⟩ := AuxNs4764.aux_lem_29426 b
    obtain ⟨U, hU⟩ := tor n n0
    refine ⟨_, (hU b o).1, ?_⟩
    show aux_sym_2788 σ (Θ (N *ᵥ aux_sym_5201 s.W (aux_sym_152 b))) (Θ (N *ᵥ aux_sym_5201 s.W (aux_sym_152 (U b))))
    rw [← aux_sym_9368, ← aux_sym_9368, hΘ σ k, jx, jx, eq_of_ring_hom_complex_lem_65 (aux_sym_7835 A) k (aux_sym_3085.aux_sym_7594 s.le γ) hγ, (hU b o).2])
  have aux_sym_5555 := aux_sym_110 (σ := σ) (aux_sym_9845 aux_sym_4982) aux_sym_4982.diff aux_sym_4982.ne aux_sym_4982.inj hD g2 g2 (by
    rintro _ ⟨b, rfl⟩
    obtain ⟨n, n0, o⟩ := AuxNs4764.aux_lem_29426 b
    obtain ⟨U, hU⟩ := tor n n0
    refine ⟨_, (hU b o).1, ?_⟩
    show aux_sym_2788 σ (aux_sym_7047 4 s.W (N' *ᵥ (N *ᵥ aux_sym_5201 s.W (aux_sym_152 b)))) (aux_sym_7047 4 s.W (N' *ᵥ (N *ᵥ aux_sym_5201 s.W (aux_sym_152 (U b)))))
    rw [← aux_sym_9368, ← aux_sym_9368, ← y2, ← y2, x1, x1, aux_sym_2778, aux_sym_2778]
    exact v3 _ _ (aux_sym_6944 K A m c s _ (h1 4).1 γ _ _ (hU b o).2))
  have c1 : ∀ b, ∃ b', auxDef_8468 (matrixComplexDef_130 s.W) σ b b' := fun b => by
    obtain ⟨z, hz⟩ := (aux_sym_5336 (aux_sym_5201 s.W b)).1
    obtain ⟨b', rfl⟩ := on z
    exact ⟨b', (v2 _ _).2 hz⟩
  have aux_sym_10146 : ∀ b b', auxDef_8468 (matrixComplexDef_130 s.W) σ b b' → aux_sym_4629 (aux_sym_7835 A) k (s.j (X b)) = s.j (X b') := fun b b' o => by
    rw [← hΘ σ k, aux_sym_9368, aux_sym_9368]
    exact (aux_sym_5336 _).2 _ ((v2 _ _).1 o)
  refine ⟨c1, fun b b' d d' o o' => ?_, fun b b' o => ⟨RingHom.ext fun z => k z z.2, aux_sym_10146 b b' o⟩, fun p p' ⟨_, o⟩ => ?_⟩
  · rw [v2, aux_sym_6682, aux_sym_6682]
    refine AuxNs6227.aux_sym_60 (aux_sym_9845 aux_sym_4982) aux_sym_4982.diff aux_sym_4982.ne aux_sym_4982.inj hD ?_ ((v2 _ _).1 o) ((v2 _ _).1 o')
    rintro _ ⟨b, rfl⟩ _ ⟨d, rfl⟩
    obtain ⟨n, n0, o⟩ := AuxNs4764.aux_lem_29426 b
    obtain ⟨n', h_step_50395, o'⟩ := AuxNs4764.aux_lem_29426 d
    obtain ⟨U, hU⟩ := tor (n * n') (mul_ne_zero n0 h_step_50395)
    have w : (n * n') • b ∈ AuxStruct291 _ := by rw [mul_comm n, mul_smul]; exact nsmul_mem o _
    have w' : (n * n') • d ∈ AuxStruct291 _ := by rw [mul_smul]; exact nsmul_mem o' _
    have := (hU (b - d) (by rw [smul_sub]; exact sub_mem w w')).1
    rw [map_sub, aux_sym_4713, aux_sym_4713, aux_sym_6682, aux_sym_6682] at this
    exact ⟨_, _, (hU b w).1, (hU d w').1, this⟩
  · obtain ⟨b', q⟩ := c1 (Y (aux_sym_4565 p))
    have e0 := aux_sym_10146 _ _ q
    rw [aux_sym_797] at e0
    have e := (congrArg (aux_sym_4629 (aux_sym_7835 A) k) (hl p)).symm.trans e0
    have r : aux_sym_2788 σ (aux_sym_7047 4 s.W (N' *ᵥ (N *ᵥ aux_sym_5201 s.W (Y (aux_sym_4565 p))))) (aux_sym_7047 4 s.W (N' *ᵥ (N *ᵥ aux_sym_5201 s.W b'))) := (aux_sym_5555 _).2 _ ((v2 _ _).1 q)
    rw [← aux_sym_9368, ← aux_sym_9368, aux_sym_797, ← y2, ← y2] at r
    refine (v2 _ _).2 (r.right ((aux_sym_4982.inj _ _).2 ?_))
    show aux_sym_5201 s.W (Y (X b')) - aux_sym_5201 s.W (Y (aux_sym_4565 p')) ∈ Λ
    rw [← aux_sym_6682, hΛ, ← map_sub]
    exact aux_sym_10871 _ ((map_sub s.j _ _).trans (sub_eq_zero.2 (e.symm.trans (Eq.trans o (hl p').symm))))
