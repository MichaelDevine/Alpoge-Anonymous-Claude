import Proofs.Derivation.DerivationMatrixDet46
import Proofs.Matrix.MatrixRingHom2
import Proofs.Derivation.DerivationMvpolySubmoduleEqZero3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.aux_sym_10278
open Matrix aux_sym_4504 aux_sym_4504.aux_sym_6424
open aux_sym_6671.aux_sym_6522 (AuxNs4585 aux_sym_3139 of_ideal_ring_hom_lem_14 aux_lem_4758 of_ring_hom_lem_98 aux_le_lem of_prime_lem_49 aux_lem_8855 aux_sym_9612 eq_zero_of_ideal_lem_4)
open aux_sym_7836 (AuxNs4060)
open Ideal (span mem_span_singleton mem_span_singleton_self)
variable {n l m m' p N k : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {Λ Λ' : aux_sym_5566.AuxStruct24 l} {R R' A B W : Type} [CommRing R] [CommRing R']
  [CommRing A] [CommRing B] [CommRing W] {a : AuxStruct76 n m R} {b : AuxStruct76 n m' R'} {x x' : R →+* A} {φ : A →+* A} {g g' G G' Y Γ : aux_sym_5046 n A}
  {Z Z' : aux_sym_3583 n A}
open MvPowerSeries

variable (p m A) in
abbrev aux_sym_7621 : Ideal (aux_sym_4890 m A) := span (insert (p : aux_sym_4890 m A) (Set.range X))
theorem aux_mem_lem_1448 : (p : aux_sym_4890 m A) ∈ aux_sym_7621 m p A := Ideal.subset_span (.inl rfl)
theorem aux_mem_lem_1681 (i) : X i ∈ aux_sym_7621 m p A := Ideal.subset_span (.inr ⟨i, rfl⟩)
theorem mem_of_ideal_ring_hom_lem_13 (f : aux_sym_4890 m A →+* B) {I : Ideal B} (h : (p : B) ∈ I) (h' : ∀ i, f (X i) ∈ I) {u} (e : u ∈ aux_sym_7621 m p A) : f u ∈ I :=
  (Ideal.span_le.2 (Set.insert_subset (show f p ∈ I by rwa [map_natCast]) (Set.range_subset_iff.2 h')) : _ ≤ I.comap f) e
theorem aux_decl_412 (ok : a.AuxNs149 p H μ Λ) (P : AuxNs4262 p A) (c : IsAdicComplete (aux_sym_7621 m p A) (aux_sym_4890 m A)) (x : R →+* A) : ∃ θ : R →+* aux_sym_4890 m A,
    AuxNs462 (aux_sym_7621 m p A) (C.comp x) θ ∧ constantCoeff.comp θ = x ∧ ∀ i, θ (a.t i) = C (x (a.t i)) + X i := by
  have := P.2
  obtain ⟨θ, ⟨h, t⟩, -⟩ := ok.aux_sym_4369 _ _ c aux_mem_lem_1448 (C.comp x) (fun i => C (x (a.t i)) + X i) fun i => by simpa using aux_mem_lem_1681 i
  exact ⟨θ, h, aux_sym_9612.ext ok.aux_sym_4369 (mem_span_singleton_self (p : A)) (fun f => by
    simpa using mem_of_ideal_ring_hom_lem_13 constantCoeff (mem_span_singleton_self (p : A)) (by simp) (h f)) fun i => by simp [t], t⟩

theorem aux_sym_4477 (aux_sym_7314 : auxDef_6781) (aux_sym_6886 : powerSeriesIdealRingHomDef) (aux_sym_4233 : idealRingHomDef_10) (aux_sym_1523 : idealDef_74) : auxDef_12837 := fun s => by
  obtain ⟨c1, c0, K⟩ := aux_decl_203 s.hH.1
  obtain ⟨c2, -, aux_sym_4233⟩ := aux_sym_4233 _ _ s.H s.hH.1
  obtain ⟨aux_sym_10146, -, aux_sym_1523⟩ := aux_sym_1523 s
  refine ⟨c1 + c2 + aux_sym_10146, by omega, ?_⟩
  rintro p e rfl cp r m R R' _ _ a a' U V N I I' π x hx y g G' f F - ok aux_sym_10448 ⟨hm, -, -, p1, p2, aux_sym_838⟩ g1 g2 fl fb aux_sym_1126 fj h_step_55184 aux_sym_4897 aux_sym_8568 h_step_52586
  have hp := e.v.hp.1
  have w : ∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1 := fun i => abs_le.2 (by
    have := e.hH.2.2 i; have := (e.s.w i).2; omega)
  have K := K p _ hp (by omega) w
  have aux_sym_4233 := aux_sym_4233 ⊤ p _ hp (by omega) w _ _ _ ok
  obtain ⟨-, aux_sym_1448, -, h_step_45741, ⟨-, sσ⟩, -⟩ := aux_sym_7314.2 p e
  obtain ⟨h_step_21536, h_step_8088, aux_sym_4537, sat⟩ := r.aux_sym_3807
  obtain ⟨-, l1, aux_sym_4958, -⟩ := aux_sym_6886 p 1 _ _ hp aux_sym_1448 h_step_45741
  obtain ⟨⟨Φ, h_step_23997, -⟩, h_step_2794, PB, -, un, -, aux_sym_519, -⟩ := aux_sym_6886 p m _ _ hp aux_sym_4958 (l1 _ r.aux_sym_9569.1)
  obtain ⟨⟨Ψ, h_step_18794, -⟩, h_step_21071, PQ, -, -, -, aux_sym_5078, -⟩ := aux_sym_6886 p m _ _ hp h_step_21536 h_step_8088
  obtain ⟨θ, h_step_28617, h_step_41897, h_step_18029⟩ := aux_decl_412 I.ok.1 aux_sym_4958 aux_sym_519 f
  obtain ⟨F', aux_sym_5369, aux_sym_4354, aux_sym_10335⟩ := aux_decl_412 I'.ok.1 h_step_21536 aux_sym_5078 F
  obtain ⟨β, hβ⟩ : ∃ β : aux_sym_4890 m _ →+* aux_sym_4890 m r.O, β = map r.ι := ⟨_, rfl⟩
  have eβ : Ψ.comp β = β.comp Φ := (un _ _ aux_sym_5078 (C.comp (r.φ.comp r.ι)) (X · ^ p) fun i => Ideal.pow_mem_of_mem _ (aux_mem_lem_1681 i) _ hp.pos).unique
    ⟨RingHom.ext fun c => by simp [hβ, h_step_18794.2.2.2], fun i => by simp [hβ, h_step_18794.2.2.1]⟩
    ⟨RingHom.ext fun c => by simp [hβ, h_step_23997.2.2.2, r.aux_sym_9569.2.1], fun i => by simp [hβ, h_step_23997.2.2.1]⟩
  have cβ : ∀ u, constantCoeff (β u) = r.ι (constantCoeff u) := fun u => hβ ▸ constantCoeff_map _ _
  have mm : ∀ M : aux_sym_5046 e.s.N _, (M.map β).map constantCoeff = (M.map constantCoeff).map r.ι := fun M => Matrix.ext fun _ _ => cβ _
  have aux_sym_6249 : ∀ i, π (I.c.t i) = I'.c.t i := fun i => by rw [(I.aux_sym_6249 i).2, (I'.aux_sym_6249 i).2, hm.2]
  have h_step_55184 : ∀ u, F (π u) = r.ι (f u) := RingHom.congr_fun h_step_55184
  have h_step_3313 : F'.comp π = β.comp θ := aux_sym_9612.ext I.ok.1.aux_sym_4369 aux_mem_lem_1448 (fun u => by
    simpa [hβ, h_step_55184] using sub_mem (aux_sym_5369 (π u)) (mem_of_ideal_ring_hom_lem_13 β aux_mem_lem_1448 (fun i => by simpa [hβ] using aux_mem_lem_1681 i) (h_step_28617 u))) fun i => by
      rw [RingHom.comp_apply, RingHom.comp_apply, h_step_18029, aux_sym_6249, aux_sym_10335, ← aux_sym_6249, h_step_55184, hβ, map_add, map_C, map_X]
  have h_step_35385 : θ.comp U.j = C.comp C := (aux_sym_8770 aux_mem_lem_1448 (fun c => (sσ c).imp fun b q => q ▸ mem_span_singleton.1 (h_step_45741 b))
    (x := (C.comp f).comp U.j) fun c => h_step_28617 _).trans (by rw [RingHom.comp_assoc, fj])
  obtain ⟨G, aux_sym_1305, -⟩ := K.exists_of_ring_hom_lem I.ok.1 PB (h_step_2794 _ h_step_23997) θ
  obtain ⟨up, T, t1, t2⟩ := K.exists_of_ring_hom_lem_3 I.ok.1 PB I.ok.2.2 aux_sym_1305 (Nat.lt_succ_self _) aux_sym_1448 (j := θ.comp U.j) (by
    rw [h_step_35385]; exact RingHom.ext fun c => (h_step_23997.2.2.2 _).trans (congrArg C (r.aux_sym_9569.1.2.2.2 c))) hx
  obtain ⟨G₁, f1, -⟩ := K.exists_of_ring_hom_lem I'.ok.1 PQ (h_step_21071 _ h_step_18794) F'
  obtain ⟨G₂, f2, -⟩ := K.exists_of_ring_hom_lem ok PQ (h_step_21071 _ h_step_18794) (F'.comp y)
  obtain rfl : G.map β = G₁ := by
    simpa [AuxNs4985] using K.aux_lem_22679 I'.ok.1 PQ I.ok.1 (Γ := 1) (fun i => by
      rw [derivationRingHomSumDef, aux_lem_10019, zero_add, one_mul, mul_one]; simp only [aux_sym_6249, aux_sym_838]; rfl) (K.aux_lem_33511 I.ok.1 V.pad p1) (by simp [AuxNs4985, p2]) f1
      (h_step_3313 ▸ of_ring_hom_lem_8 aux_sym_1305 β eβ)
  have aux_sym_10146 : AuxNs4985 Ψ (T.map β) G₂ (g.map F') := by
    have c := K.aux_lem_22679 I'.ok.1 PQ ok (fun i => fl _) fb aux_sym_1126 f1 f2
    obtain ⟨_, q⟩ := (of_ring_hom_lem_14 up β).2.1
    rw [Matrix.map_mul, show (x.map V.j).map F' = (x.map (θ.comp U.j)).map β from Matrix.ext fun i j =>
      hm.1 ▸ RingHom.congr_fun h_step_3313 _, AuxNs4985, Matrix.map_mul, mul_assoc, ← show _ = _ from aux_decl_902 t2 β eβ, ← mul_assoc, ← mul_assoc] at c
    exact aux_eq_lem_3120 (PQ.1.pow _) q c
  subst aux_sym_4354
  have aux_sym_10862 := of_ring_hom_lem_48 (aux_decl_274 g1) F'
  obtain ⟨f', k, ⟨aux_sym_5336, -, G₃, aux_sym_2616, aux_sym_4544⟩, t⟩ := aux_sym_1523 p e rfl (by omega) r m R' a' _ _ (T.map constantCoeff) _ ok aux_sym_10448 aux_sym_4897 aux_sym_8568 h_step_52586
    (of_ring_hom_lem_48 aux_sym_10862 constantCoeff).1 (of_ring_hom_lem_53 t1 _) (of_ring_hom_lem_8 f2 _ (eq_of_ring_hom_lem_23 aux_sym_6886 hp h_step_18794).symm) (mm T ▸ aux_decl_902 aux_sym_10146 _ (eq_of_ring_hom_lem_23 aux_sym_6886 hp h_step_18794).symm)
  obtain ⟨⟨z, κ⟩, ⟨aux_sym_8407, aux_sym_6691, ⟨h_step_51571, aux_sym_9157, aux_sym_6327⟩, Y, t', aux_sym_7699⟩, -⟩ := aux_sym_4233 _ m _ Φ f' G₃ T k h_step_23997 ((Ideal.isRadical_iff_quotient_reduced _).1
    fun b ⟨j, h⟩ => mem_span_singleton.2 (sat b (mem_span_singleton.1 (aux_sym_4537.isPrime.mem_of_pow_mem j
      (map_pow r.ι b j ▸ aux_le_lem r.ι h))))) aux_sym_2616 t1 aux_sym_5336 aux_sym_4544
  have q : (F'.comp y, (g.map F')⁻¹) = (β.comp z, κ.map β) := (aux_sym_4233 _ m _ Ψ _ _ _ _ h_step_18794 inferInstance (of_ring_hom_lem_8 aux_sym_2616 r.ι r.aux_sym_9569.2.1) (of_ring_hom_lem_53 t1 β)
    (of_ring_hom_lem_48 aux_sym_5336 r.ι) ((mm T).symm ▸ aux_decl_902 aux_sym_4544 r.ι r.aux_sym_9569.2.1)).unique ⟨aux_lem_28887 aux_sym_10862, aux_lem_100 (aux_decl_667 g2 _) (det_lem_27 aux_sym_10862), ⟨_, f2, aux_sym_7539 aux_sym_10146 (det_lem_27 aux_sym_10862)⟩, _, t, by
      rw [aux_lem_25977 (det_lem_27 aux_sym_10862)]; exact nonsing_inv_mul_cancel_left _ _ (det_lem_27 (of_ring_hom_lem_48 aux_sym_10862 _))⟩ ⟨of_ring_hom_lem_48 aux_sym_8407 β, aux_decl_667 aux_sym_6691 β,
      ⟨_, of_ring_hom_lem_8 aux_sym_9157 β eβ, aux_decl_902 aux_sym_6327 β eβ⟩, _, (RingHom.ext fun u => (cβ _).symm : r.ι.comp (constantCoeff.comp z) =
        constantCoeff.comp (β.comp z)) ▸ of_ideal_ring_hom_lem_14 r.ι (aux_le_lem _) t', by rw [mm, ← Matrix.map_mul, aux_sym_7699]⟩
  obtain ⟨aux_sym_1323, aux_sym_1492⟩ := Prod.ext_iff.1 q
  refine ⟨_, _, _, _, θ, map constantCoeff, β, F', ⟨by rw [RingHom.comp_assoc, h_step_35385]; exact RingHom.ext fun c => by simp,
    h_step_41897 ▸ RingHom.ext fun u => constantCoeff_map constantCoeff (θ u), fun i => by
      rw [← (I.aux_sym_6249 i).2, RingHom.comp_apply, h_step_18029, map_add, map_C, map_X]; rfl⟩, fun b h => ?_, PQ.1, h_step_3313, ?_⟩
  · rw [← map_natCast C p, aux_sym_5200.coeff_iff_lem_15] at h ⊢
    exact fun d => sat _ (by simpa [hβ] using h d)
  rintro _ (⟨u, rfl⟩ | ⟨i, j, rfl⟩)
  · exact ⟨_, (RingHom.congr_fun aux_sym_1323 u).symm⟩
  · exact ⟨_, congrFun (congrFun ((aux_lem_25977 (det_lem_27 aux_sym_8407) β).trans ((congrArg _ aux_sym_1492.symm).trans (nonsing_inv_nonsing_inv _ (det_lem_27 aux_sym_10862)))) i) j⟩

end aux_sym_6671.aux_sym_6390.aux_sym_10278
