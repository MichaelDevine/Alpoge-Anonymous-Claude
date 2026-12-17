import Proofs.General.AuxDefs36

noncomputable section
namespace aux_sym_5167.AuxNs2369.aux_sym_126
open CategoryTheory AlgebraicGeometry Module NumberField Height IntermediateField Filter AuxNs409

theorem aux_lem_658 : auxDef_2978 := by
  intro g ex ap aux_sym_10261 fa ch Φ χ u n N 𝒰 E L _ _ _ _ K _ e q W p z G a he h
  obtain ⟨⟨Ω, _, ℓ, hl⟩, m⟩ := g.fld_1732 𝒰 L
  obtain ⟨c0, ψ, hψ⟩ := m E K Ω e ℓ (fun k => algebraMap _ _) he hl
  have := c0 fun _ => inferInstance
  let _ := ψ.toAlgebra
  choose p' hp using fun j => ex Φ.toAuxStruct314 𝒰 E K e (fun k => p k j) he
  obtain ⟨Q, hQ⟩ := ex Φ.toAuxStruct314 𝒰 L Ω ℓ q hl
  have aux_sym_3389 := aux_sym_10261 _ 𝒰 E K e _ he L Ω ℓ _ ψ q _ Q hl hψ (fun k => (h k).1.aux_sym_7162.1) (hp 0) hQ
  have mU := fun k => Φ.X.basicOpen_le _ (h k).2.2
  choose t ρ _ r1 r2 aux_sym_1252 using fun k => ch _ χ.toAuxStruct203 _ _ _ _ (h k).1.aux_sym_7162.1 (mU k)
  obtain ⟨_, ρ', -, s1, -, aux_sym_7098⟩ := ch _ χ.toAuxStruct203 K Ω _ Q aux_sym_3389 ((hQ.1 _).2 (.of_forall mU))
  obtain ⟨M, hM⟩ := g.fld_1927 _ _ χ.δ χ.fld_2489 u
  have e1 := (g.fld_1880 𝒰 E L K Ω e ℓ he hl hψ _ _ u _ M N t ρ (fun i k => z k i) G
    (χ.fld_2489.elim fun _ P => P.elim fun P _ => P.toGenerators.finiteType) hM fun k => ⟨(h k).1.aux_sym_7162.2.2.1,
      ⟨r2 k, (aux_sym_1252 k).trans (h k).1.aux_sym_7162.2.1⟩, by
        obtain ⟨φ, f1, f2⟩ := (g.fld_782 _ _ (q k)).1
        obtain ⟨v, w⟩ := (f1 _ _).1 (r1 k (χ.δ u))
        exact w ▸ (f2 _).2 (((g.fld_1671 _).2.2 _ χ.mem _ _ (mU k)).2.2 (h k).2.2), (h k).2.1.1⟩).2
  rw [show (fun b => ℓ fun k => ρ k b) = ρ' from funext fun b => by
    obtain ⟨φ, f1, -⟩ := (g.fld_782 _ _ Q).1
    exact ((f1 _ _).1 ((hQ.2 _ _).2 (.of_forall fun k => r1 k b))).2.symm.trans ((f1 _ _).1 (s1 b)).2, aux_sym_7098] at e1
  obtain ⟨T, eT⟩ : ∃ T, adjoin K (aux_sym_77 Q) = T := ⟨_, rfl⟩
  obtain ⟨aux_sym_2, fa⟩ := fa T Ω (algebraMap T Ω)
  obtain ⟨q', rfl⟩ := fa _ Q fun w v => ⟨⟨w, eT.le (subset_adjoin _ _ v)⟩, rfl⟩
  have aux_sym_2124 := ((g.fld_782 _ _ q').2.2 Ω (algebraMap T Ω)).2
  have aux_sym_5862 : ∀ S : Set T, adjoin K (Subtype.val '' S) = T → adjoin K S = ⊤ := fun S v =>
    lift_injective T (by rw [lift_adjoin, IntermediateField.lift_top, v])
  choose O hO _ using fun j => g.fld_2184 𝒰 L Ω ℓ (fun k _ => W k j) hl fun k => ⟨fun _ _ => le_rfl, fun _ _ _ a _ => mul_mem a,
    fun _ _ _ a _ => add_mem a, (W k j).mem_or_inv_mem, fun N => by simpa using ((h k).1.aux_sym_3745 j).1 ((N : ℕ) : E k)⁻¹⟩
  simp only [exists_const, SetLike.mem_coe] at hO
  have lt : ∀ j (x : T) w (c : ∀ k, E k), x.1 = ℓ w → (∀ᶠ k in 𝒰, (W k j).valuation (w k - algebraMap _ _ (c k)) < 1) →
      ((O j).comap (algebraMap T Ω)).valuation (x - algebraMap K T (e c)) < 1 := fun j x w c v1 v2 => by
    have v3 : algebraMap T Ω (x - algebraMap K T (e c)) = ℓ fun k => w k - algebraMap _ _ (c k) :=
      (congrArg₂ (· - ·) v1 (hψ c)).trans (map_sub ℓ _ _).symm
    simp only [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at v2 ⊢
    refine or_iff_not_imp_left.2 fun n v => ?_
    rw [← map_eq_zero (algebraMap T Ω), v3, hl.2, ← Ultrafilter.eventually_not] at n
    rw [ValuationSubring.mem_comap, map_inv₀, v3, inv_eq_of_mul_eq_one_right (b := ℓ fun k => (w k - algebraMap _ _ (c k))⁻¹) (by
      rw [← map_mul, ← map_one ℓ, ← sub_eq_zero, ← map_sub, hl.2]
      exact n.mono fun k a => sub_eq_zero.2 (mul_inv_cancel₀ a)), hO] at v
    obtain ⟨k, a1, a2, a3⟩ := (n.and (v.and v2)).exists
    exact a3.elim a1 (· a2)
  obtain ⟨G', g1, g2, aux_sym_8244, aux_sym_10718⟩ := g.fld_279 𝒰 E L K Ω e ℓ he hl hψ N G fun k => ⟨(h k).2.1.1.2.1, (h k).2.1.1.2.2.2⟩
  let z' : Fin 2 → T := fun i => ⟨ℓ fun k => z k i, eT.le (e1.ge (subset_adjoin _ _ ⟨i, rfl⟩))⟩
  have tr : Transcendental K (z' 0) := (transcendental_algebraMap_iff (algebraMap T Ω).injective).1
    (g.fld_1019 𝒰 E L K Ω e ℓ he hl hψ _ fun k => (h k).2.1.2.1).1
  have id : ∀ (F : Type) [Field F] (x : Spec (.of F) ⟶ Φ.T), spec (RingHom.id F) ≫ x = x := fun F _ x =>
    (congrArg (· ≫ x) (Spec.map_id _)).trans (Category.id_comp x)
  refine ⟨T, _, _, q', fun j => (O j).comap (algebraMap T Ω), p', z', G', ⟨⟨(cancel_epi (spec (algebraMap T Ω))).1 ?_,
    aux_sym_5862 _ (Eq.trans (congrArg _ (Set.ext fun w => ?_)) eT), ⟨_, tr⟩,
    ((hp 0).1 (Φ.π ⁻¹ᵁ ⟨_, (g.fld_735 _).2.1⟩)).2 (.of_forall fun k => (h k).1.aux_sym_7162.2.2.2)⟩,
    fun j => (aux_sym_10261 _ 𝒰 E K e _ he E K e (fun _ => .id _) (.id _) _ _ _ he (fun _ => rfl)
      (fun k => ((h k).1.base j).trans (id _ _).symm) (hp 0) (hp j)).trans (id _ _),
    fun i j v => (ap _ 𝒰 E K e _ he _ _ (hp i) (v ▸ hp j)).exists.elim fun k v => (h k).1.injective v, fun j => ⟨fun c => ?_, fun f c v => ?_⟩,
    fun j => by_contra fun v => (((hp j.succ).1 ⟨_, Φ.z.isClosedEmbedding.isClosed_range.isOpen_compl⟩).1 v).exists.elim
      fun k v => v ((h k).1.mem j)⟩,
    ⟨⟨aux_sym_5862 _ ((congrArg _ (Set.range_comp _ _).symm).trans (e1.symm.trans eT)), g1, (algebraMap T Ω).injective ?_, g2⟩, tr,
      fun j => (Ultrafilter.eventually_or.1 (.of_forall fun k => (h k).2.1.2.2 j)).imp
        (fun v w => Ultrafilter.eventually_not.1 v ((hO j _).1 w)) (lt j _ _ _ rfl)⟩, aux_sym_8244, hp 0⟩
  · rw [← Category.assoc, aux_sym_3389, ← Category.assoc _ (spec _), ← Spec.map_comp]
    rfl
  · exact ⟨fun ⟨x, ⟨f, v⟩, w⟩ => ⟨f, (aux_sym_2124 _ _).2 ⟨x, v, w⟩⟩, fun ⟨f, v⟩ => ((aux_sym_2124 _ _).1 v).imp fun _ v => ⟨⟨f, v.1⟩, v.2⟩⟩
  · obtain ⟨c, rfl⟩ := he.1 c
    exact (congrArg (· ∈ O j) (hψ c)).mpr ((hO j _).2 (.of_forall fun k => ((h k).1.aux_sym_3745 j).1 _))
  · obtain ⟨c, rfl⟩ := he.1 c
    choose! w hw using fun k => ((h k).1.aux_sym_3745 j).2 f (c k)
    replace v := (((hp j).2 f c).1 v).mono hw
    exact ((aux_sym_2124 _ _).1 ((hQ.2 f w).2 (v.mono fun _ => And.left))).imp fun x y => ⟨y.1, lt j x w c y.2 (v.mono fun _ => And.right)⟩
  · rw [map_zero, ← MvPolynomial.aeval_algebraMap_apply]
    exact (aux_sym_10718 fun i k => z k i).trans ((hl.2 _).2 (.of_forall fun k => (h k).2.1.1.2.2.1))

end aux_sym_5167.AuxNs2369.aux_sym_126
