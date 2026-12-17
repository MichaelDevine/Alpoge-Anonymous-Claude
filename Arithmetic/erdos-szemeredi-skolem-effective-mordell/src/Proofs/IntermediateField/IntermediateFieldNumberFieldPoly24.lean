module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly18
public import Proofs.NumberField.NumberFieldPolyLocalization
public import Proofs.Polynomial.PolyRingHomSubringLt

@[expose] public section

noncomputable section

open NumberField Module Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

namespace AuxStruct320

variable {s : AuxNs1294} {d : ℕ} {Ω : Type} (V : AuxStruct320 s d Ω)

theorem aux_lem_26371 (o : Ω) : (V.X o).AuxStruct (V.J o) (V.e o) := (V.admissible o).toAuxStruct

theorem aux_lem_26256 : ∃ G : s.σ.Γ → V.AuxNs109[X][Y], (∀ c, (G c).Monic ∧ AuxNs5989 s.σ.auxDef_1669 (G c)) ∧
    ∀ c o, (G c).map (mapRingHom (V.aux_sym_42 o)) = (V.C o).G c := by
  choose G hG using fun c => poly_exists_lem_11 (X := V.X) (J := V.J) (e := V.e) (la := V.aux_sym_7090 c)
    s.σ.two_le V.aux_lem_26371 (fun o => ⟨_, (V.C o).aux_sym_4741 c⟩)
  exact ⟨G, fun c => ⟨(hG c).1, (hG c).2.1⟩,
    fun c o => ((hG c).2.2 o).aux_lem_11925.aux_lem_392 ((V.C o).aux_sym_4741 c).aux_lem_11925⟩

theorem aux_lem_4866 : ∃ t : ∀ o, (V.X o).F, (∀ o, t o ≠ 0) ∧ ∀ c j,
    AuxNs694 V.X V.J V.e (V.aux_sym_7090 s.σ.aux_decl_918) 4 fun o => t o • auxDef_11738 (V.e o) (V.aux_sym_7090 c) j := by
  obtain ⟨t, ht, hb⟩ := aux_ne_zero_lem_871 (la := V.aux_sym_7090 (s.σ.base 0)) (la' := V.aux_sym_7090 (s.σ.base 1))
    s.σ.two_le V.aux_lem_26371
    (fun o => ⟨_, _, (V.C o).aux_sym_4741 _, (V.C o).aux_sym_4741 _, (V.C o).covers⟩)
  refine ⟨t, ht, fun c j => ⟨fun o => ?_, ?_⟩⟩
  · refine Submodule.smul_mem _ _ ?_
    simp only [auxDef_11738, sumDef_201]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [← nsmul_eq_mul]
    exact Submodule.smul_of_tower_mem _ _ ((V.aux_lem_26371 o).span_eq ▸ Submodule.subset_span ⟨a, rfl⟩)
  · have e : (fun o => t o • auxDef_11738 (V.e o) (V.aux_sym_7090 c) j /
        aux_sym_1376 (V.X o).F (V.X o).x (auxDef_2065 (auxDef_11738 (V.e o) (V.aux_sym_7090 s.σ.aux_decl_918))) ^ 4) =
        ∑ a, ((V.aux_sym_7090 c j a : ℕ) : ∀ o, (V.X o).K) * fun o => t o • V.e o a /
          aux_sym_1376 (V.X o).F (V.X o).x (auxDef_2065 (auxDef_11738 (V.e o) (V.aux_sym_7090 s.σ.aux_decl_918))) ^ 4 := by
      funext o
      simp only [auxDef_11738, sumDef_201, Finset.smul_sum, Finset.sum_div, Finset.sum_apply, Pi.mul_apply,
        Pi.natCast_apply]
      exact Finset.sum_congr rfl fun a _ => by rw [← mul_smul_comm, mul_div_assoc]
    rw [e]
    exact Subring.sum_mem _ fun a _ => Subring.mul_mem _ (natCast_mem _ _) (hb a).bounded

theorem poly_exists_lem_3 {G : s.σ.Γ → V.AuxNs109[X][Y]} (hG : ∀ c o, (G c).map (mapRingHom (V.aux_sym_42 o)) = (V.C o).G c)
    {k : ℕ} (hk : 0 < k) {w : ∀ o, (V.X o).K} (hw : AuxNs694 V.X V.J V.e (V.aux_sym_7090 s.σ.aux_decl_918) k w) :
    ∃ N : V.AuxNs109[X][Y], AuxNs5989 (k * s.σ.auxDef_1669 ^ 2) N ∧ ∀ o,
      (V.X o).PolyStruct ((V.C o).aux_sym_10431 s.σ.aux_decl_918) ((V.C o).aux_sym_2797 s.σ.aux_decl_918) ((V.C o).G s.σ.aux_decl_918)
        k (w o) (N.map (mapRingHom (V.aux_sym_42 o))) := by
  obtain ⟨N, -, hN, hN'⟩ := hw.aux_lem_4706 s.σ.two_le V.aux_lem_26371 (fun o => ⟨_, (V.C o).aux_sym_4741 _⟩)
    (G' := G s.σ.aux_decl_918) (fun o => by rw [hG]; exact (V.C o).aux_sym_4741 _) hk
  refine ⟨N, hN, fun o => ?_⟩
  have := hN' o
  rwa [hG] at this

theorem alg_hom_of_poly_lem_13 {π : V.AuxNs109[X]} (hπ : ∀ o, π.map (V.aux_sym_42 o) = (V.C o).π) {a : Fin s.β.r → V.AuxNs109}
    (ha : ∀ o i, V.aux_sym_42 o (a i) = (V.C o).a i) :
    AuxNs4401.polyRingHomAlgHomDef_2 (fun o => (algebraMap (V.X o).F (V.X o).aux_sym_354).comp (V.aux_sym_42 o))
      (fun o => algebraMap (V.X o).K (V.X o).L ((V.C o).aux_sym_10431 s.σ.aux_decl_918)) π a := by
  intro o
  have aux_sym_398 : aeval (algebraMap (V.X o).K (V.X o).L ((V.C o).aux_sym_10431 s.σ.aux_decl_918))
      (π.map ((algebraMap (V.X o).F (V.X o).aux_sym_354).comp (V.aux_sym_42 o))) =
      algebraMap (V.X o).K (V.X o).L (aeval ((V.C o).aux_sym_10431 s.σ.aux_decl_918) (V.C o).π) := by
    rw [← Polynomial.map_map, hπ, aeval_map_algebraMap, aeval_algebraMap_apply]
  have hai : ∀ i, ((algebraMap (V.X o).F (V.X o).aux_sym_354).comp (V.aux_sym_42 o)) (a i) =
      algebraMap (V.X o).F (V.X o).aux_sym_354 ((V.C o).a i) := fun i => by rw [RingHom.comp_apply, ha]
  refine ⟨fun i j hij => (V.C o).injective ((algebraMap (V.X o).F (V.X o).aux_sym_354).injective (by
    simpa only [hai] using hij)), fun P hP aux_sym_8036 => ?_⟩
  rw [aux_sym_398] at aux_sym_8036 ⊢
  exact (V.C o).branch _ rfl P hP fun i => by rw [← hai]; exact aux_sym_8036 i

theorem poly_ne_zero_lem_31 (b : AuxNs1848 s V.AuxNs109)
    (hG : ∀ c o, (b.aux_sym_4716 c).map (mapRingHom (V.aux_sym_42 o)) = (V.C o).G c)
    (hπ : ∀ o, (AuxNs4401.polyCoeffSumDef_2 b.branch).map (V.aux_sym_42 o) = (V.C o).π)
    (h_step_42392 : AuxNs4401.AuxNs364 b.branch b.core) (η : s.auxDef_1933) :
    ∃ (U : V.AuxNs109[X][Y]) (D : V.AuxNs109[X]), (∀ o, D.map (V.aux_sym_42 o) ≠ 0) ∧ b.aux_sym_4716 (s.auxDef_10157 η) ∣
      U * (derivative (b.aux_sym_4716 (s.auxDef_10157 η)) ^ s.σ.auxDef_1669 * Polynomial.C (derivative (b.auxDef_6200 η))) -
        Polynomial.C (D.comp (b.aux_sym_4650 η)) := by
  have hρ : b.aux_sym_91 η * b.aux_sym_8676 η = 1 := by
    rcases η with c | v
    · simp [AuxNs1848.aux_sym_91, AuxNs1848.aux_sym_8676]
    · exact h_step_42392.inverse _ _ v.2.1.symm
  have hn : 0 < s.σ.auxDef_1669 := lt_of_lt_of_le (by norm_num) s.σ.aux_le_lem_2594
  refine AuxNs2579.aux_ne_zero_lem_630 (x := fun o => (V.C o).aux_sym_10431 (s.auxDef_10157 η))
    (y := fun o => (V.C o).aux_sym_2797 (s.auxDef_10157 η)) hn (s.aux_lt_lem_867 η) (b.aux_lem_31578 _)
    (fun o => by rw [hG]; exact ((V.C o).aux_sym_4741 _).aux_lem_11925) (b.aux_lem_20263 η) hρ _ fun o => ?_
  have hP := ((V.C o).aux_sym_4741 (s.auxDef_10157 η)).aux_sym_356.2.1
  rw [Polynomial.map_mul, Polynomial.map_pow, ← derivative_map, hG, map_mul, map_pow, Polynomial.map_C,
    aevalAeval_C]
  refine mul_ne_zero (pow_ne_zero _ hP) ?_
  rcases η with c | v
  · simp [AuxNs1848.auxDef_6200]
  · have h_step_9073 : (b.auxDef_6200 (.inr v)).map (V.aux_sym_42 o) = (V.C o).π := hπ o
    rw [coe_mapRingHom, ← derivative_map, h_step_9073]
    intro h0
    have hd : ((V.C o).π).natDegree = s.β.d := le_antisymm (V.C o).monic.2
      (le_natDegree_of_ne_zero (by rw [(V.C o).monic.1]; exact one_ne_zero))
    have hD : derivative (V.C o).π = 0 :=
      transcendental_iff.1 ((V.C o).aux_lem_18760 s.σ.aux_decl_918) _ h0
    have := derivative_eq_zero.1 hD
    have := s.β.d_pos
    omega

end AuxStruct320

end aux_sym_5167.aux_sym_3096
