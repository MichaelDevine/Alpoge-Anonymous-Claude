import Proofs.MvPolynomial.MvpolyMatrixDet56
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEq11

noncomputable section

open MvPolynomial IntermediateField aux_sym_4033 aux_sym_4033.aux_sym_7037
open Filter hiding map

namespace aux_sym_7646.E

namespace aux_sym_3205
open aux_sym_4033.aux_sym_7037.aux_sym_2359

theorem aux_decl_44 (o : AuxStruct3) (gi : complexDef_376) (aux_sym_7356 : ringHomDef_137) (D : AuxStruct249) (h : ∀ e, aux_sym_49 D.n D.d D.a D.b e D.G)
    (c : matrixCoeffEvalDef (aux_sym_6188 D.y) (D.N - (D.n + 1)) D.e (aux_sym_3187 D.G)) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : Algebra K ℂ) (z : Fin D.T → K) (F : aux_sym_6570 D.s D.N K),
      D.y = algebraMap K ℂ ∘ z ∧ adjoin ℚ (Set.range z) = ⊤ ∧ aux_sym_3187 D.G = map (algebraMap K ℂ) F ∧ AuxNs2921 D.n D.d D.a D.b F ∧
        ∀ O : ValuationSubring K, Set.range z ⊆ O → auxDef_105 (D.N - (D.n + 1)) D.d O F := by
  obtain ⟨K, _, _, _, z, e, top⟩ := aux_sym_4033.aux_sym_7037.aux_sym_2359.gen D.y
  have sub : ∀ O : ValuationSubring K, Set.range z ⊆ O → aux_sym_6188 D.y ⊆ algebraMap K ℂ '' O := fun O l => by
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [⟨0, O.zero_mem, map_zero _⟩, ⟨z i, l ⟨i, rfl⟩, (congrFun e i).symm⟩]
  obtain ⟨F, hF⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap K ℂ) (x := aux_sym_3187 D.G)).2 fun a m => by
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 m
    exact Set.image_subset_range _ _ (sub ⊤ (fun _ _ => ValuationSubring.mem_top _) (c.1 α))
  have g := (gi _ _ _ _ _ _ D.G (h 0).2.1).2 h
  rw [← hF] at g c
  replace g := ((o.fld_484 _ _ _ _ _ _ K F).2 ℂ _).1 g
  exact ⟨K, _, ‹_›, _, z, F, e, top, hF.symm, g, fun O l =>
    ⟨F, 1, (aux_sym_7356 _ _ _ _ _ K ℂ _ F g.aux_sym_3079).2 O _ (sub O l) c, (o.aux_sym_6299 _ _ _ _).1.symm⟩⟩

theorem aux_sym_8187 (o : AuxStruct3) (sz : AuxNs302) {s N p : ℕ} {K ι : Type} [Field K] [CharZero K] [Algebra K ℂ] [Fintype ι] {z : ι → K}
    (top : adjoin ℚ (Set.range z) = ⊤) {F : aux_sym_6570 s N K} {τ : Fin p → K} {g : GL (Fin N) (AlgebraicClosure K)}
    {_ : Algebra ℚ (AlgebraicClosure K)} (ga : ∀ α, IsAlgebraic (adjoin ℚ (Set.range fun a => algebraMap K (AlgebraicClosure K) (τ a)))
      ((aux_sym_6299 g.val (map (algebraMap K (AlgebraicClosure K)) F)).coeff α)) :
    ∀ᶠ b in atTop, AuxNs3684 b (map (algebraMap K ℂ) F) (algebraMap K ℂ ∘ z) (algebraMap K ℂ ∘ τ) := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : AlgebraicClosure K →+* ℂ, ψ.comp (algebraMap K _) = algebraMap K ℂ :=
    ⟨_, (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).comp_algebraMap⟩
  have e : aux_sym_6299 (g.val.map ψ) (map (algebraMap K ℂ) F) = map ψ (aux_sym_6299 g.val (map (algebraMap K _) F)) := by
    rw [((o.aux_sym_6299 _ _ _ _).2.2.2.2.2.1 ℂ ψ).1, MvPolynomial.map_map, hψ]
  have a1 := eventually_all.2 fun i => eventually_all.2 fun j => ((sz _ ℂ (algebraMap K ℂ ∘ z) _).2 (aux_sym_299 (K := K) ψ
    (fun a => (RingHom.congr_fun hψ a).symm ▸ aux_sym_208 (algebraMap K ℂ) (top.ge trivial)) (Algebra.IsAlgebraic.isAlgebraic (g.val i j)))).1
  have a2 := (eventually_all_finite (fin _)).2 (Set.forall_mem_range
    (p := fun c => ∀ᶠ b in atTop, aux_sym_9507 b (algebraMap K ℂ ∘ τ) (ψ c)).2 fun α =>
      ((sz _ ℂ (algebraMap K ℂ ∘ τ) _).2 (aux_sym_299 ψ (fun a => hψ ▸ aux_sym_208 ψ a.2) (ga α))).1)
  filter_upwards [a1, a2] with b u v
  exact ⟨g.val.map ψ, g⁻¹.val.map ψ, by rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero ψ) (map_one ψ)], u,
    fun α => by rw [e, coeff_map]; exact v _ ⟨α, rfl⟩⟩

end aux_sym_3205

theorem aux_lem_7771 : AuxStruct3 → AuxStruct338 → complexDef_376 → ringHomDef_137 → auxDef_3309 → AuxNs416 complexDef_76 := by
  intro o e gi aux_sym_7356 ⟨hm, cl, fib, aux_sym_3081⟩ D
  by_cases h : ∀ e, aux_sym_49 D.n D.d D.a D.b e D.G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h
    exact ⟨k, fun _ _ g => (hk (g k le_rfl)).elim⟩
  by_cases c : (0 < D.a ∧ D.b = 0) ∧ matrixCoeffEvalDef (aux_sym_6188 D.y) (D.N - (D.n + 1)) D.e (aux_sym_3187 D.G)
  swap
  · exact ⟨0, fun _ a _ b => (c ⟨a, b⟩).elim⟩
  obtain ⟨K, _, _, _, z, F, aux_sym_5223, top, aux_sym_8653, aux_sym_3431, mod⟩ := aux_sym_3205.aux_decl_44 o gi aux_sym_7356 D h c.2
  rw [c.1.2] at aux_sym_3431
  obtain ⟨c', θ, aux_sym_5495, tor⟩ := hm D.a c.1.1 D.N D.n D.d (AuxStruct7 D.s D.N D.d)
  obtain ⟨𝒞, hC⟩ := cl _ _ _ _ _ _ θ tor
  obtain ⟨p, m, τ, f, g, aux_sym_5436, aux_sym_1305, ga, fr⟩ := fib _ _ _ _ _ _ c' θ 𝒞 aux_sym_5495 ℚ K F {Set.range z} ((hC K F).2 aux_sym_3431) (Set.finite_singleton _)
    fun T q O _ l => mod O (Set.mem_singleton_iff.1 q ▸ l)
  obtain ⟨k, l, u, v⟩ := ((eventually_ge_atTop p).and ((aux_sym_3081 _ K p m z τ f top aux_sym_5436 aux_sym_1305 fun O q => by
    simpa only [Set.mem_singleton_iff, exists_eq_left, Set.range_subset_iff, SetLike.mem_coe] using fr O q).and
      (aux_sym_3205.aux_sym_8187 o e.sized top ga))).exists
  refine ⟨k, fun E _ _ _ => ⟨p, l, algebraMap K ℂ ∘ τ, ?_⟩⟩
  rw [aux_sym_5223, aux_sym_8653]
  exact ⟨((e.transfer _ K ℂ _ E k p z).2 _).2 ⟨τ, rfl, u E⟩, v⟩

end aux_sym_7646.E
