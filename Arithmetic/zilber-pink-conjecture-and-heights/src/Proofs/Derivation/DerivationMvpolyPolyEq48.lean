import Proofs.MvPolynomial.MvpolyMatrixDetNeZero10
import Proofs.Derivation.DerivationMatrixSubmodule4
import Proofs.Ideal.IdealRingHomPrimeMem
import Proofs.Derivation.DerivationPowerSeriesMatrix

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.aux_sym_1455
open Matrix aux_sym_4504 aux_sym_4504.K aux_sym_4504.A aux_sym_4504.aux_sym_6424 AuxStruct54
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 auxDef_12172 aux_sym_3127 AuxNs2220)

theorem aux_sym_110 {n l m : ℕ} {H : aux_sym_7836.AuxNs4060 n l} {μ} {A : Type} [CommRing A] (G : aux_sym_4504.aux_sym_6424.AuxStruct77 H μ A) {Γ c Γ' c' X : aux_sym_5046 n A} {q r t : A} {u v : Fin m → A}
    {Y : Fin m → aux_sym_3583 n A} (lw : Fin m → Fin n) (hl : ∀ j, H.wt (lw j) ⬝ᵥ μ < 0) (aux_sym_1211 : IsUnit (of fun i j => Y i (lw j)).det)
    (h1 : Γ' + Γ * X = ad H.L A (∑ j, u j • Y j) * Γ) (h2 : c' + c * t • X = ad H.L A (∑ j, v j • Y j) * c) (h : q • Γ = r • c)
    (f : AuxNs6441 H μ Γ) (f1 : AuxNs6441 H μ Γ') (f2 : AuxNs6441 H μ c') (un : IsUnit (q • Γ).det) : t • u = v ∧ q • t • Γ' = r • c' := by
  have E : ad H.L A (∑ j, (t • u - v) j • Y j) * q • Γ = q • t • Γ' - r • c' := by
    have : ∑ j, (t • u - v) j • Y j = t • ∑ j, u j • Y j - ∑ j, v j • Y j := by
      simp only [Pi.sub_apply, Pi.smul_apply, sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, smul_assoc]
    rw [this, L.aux_sym_6328, L.aux_sym_8511, sub_mul, smul_mul_assoc, mul_smul_comm, ← h1, h, mul_smul_comm, ← h2, smul_add r, ← smul_mul_assoc, ← h]
    simp only [smul_add, smul_mul_assoc, mul_smul_comm, smul_comm t q]
    abel
  have F : AuxNs6441 H μ (q • t • Γ' - r • c') := fun i j k => by simp [f1 i j k, f2 i j k]
  rw [← E] at F
  have s := G.aux_sym_8367 (aux_iff_lem_1697.1 (of_det_lem_7 (fun i j k => by simp [f i j k]) un.isRegular F))
  have z : t • u - v = 0 := vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 aux_sym_1211) (Eq.trans (funext fun j => by_contra fun k =>
    (hl j).not_ge (s (lw j) fun z => k ((Finset.sum_apply _ _ _).symm.trans z))) (zero_vecMul _).symm)
  rw [z] at E
  exact ⟨sub_eq_zero.1 z, sub_eq_zero.1 (E.symm.trans (by simp [L.aux_eq_zero_lem_1359]))⟩
def derivationDef {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (d : Derivation R A A) : aux_sym_10287 A :=
  .mk' d.toLinearMap.toAddMonoidHom.toIntLinearMap d.leibniz
theorem aux_decl_282 {n l m : ℕ} {H : aux_sym_7836.AuxNs4060 n l} {A B R : Type} [CommRing A] [CommRing B] [CommRing R] (s : A →+* B) (x : R →+* A) (u : Fin m → A)
    (Y : Fin m → aux_sym_3583 n R) : (ad H.L A (∑ j, u j • fun r => x (Y j r))).map s = ad H.L B (∑ j, s (u j) • fun r => s.comp x (Y j r)) :=
  (aux_eq_lem_10227 s _).symm.trans (congrArg _ (funext fun r => by simp [Finset.sum_apply]))
variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {L N k : ℕ} {a a' : aux_sym_9729 e L}
  {S B A : Type} [CommRing S] [CommRing B] [CommRing A] {𝓗 : Set (aux_sym_5046 D.n ℚ)} (ι : a.R →+* B) (ι' : a'.R →+* B) {ω : B} {ζ : e.w.V} (c : aux_sym_5046 e.s.N B)
  (x : a.R →+* S) (x' : a'.R →+* S) (Γ : aux_sym_5046 e.s.N S)
theorem aux_decl_311 {g : aux_sym_5046 e.s.N A} : AuxNs6498.AuxNs6441 g ↔ AuxNs6441 e.H e.μ g := forall₂_congr fun i j => imp_congr_left (by
  have := e.hH.2.2 i
  have := e.hH.2.2 j
  rw [Fin.lt_def]
  omega)
theorem aux_decl_49 (m : a ∈ e.𝒜 L) (h : AuxNs4262 p S) (δ : aux_sym_10287 S) (f) : δ (x f) = ∑ j, δ (x (a.t j)) * x (a.d j f) :=
  have := h.2
  let ⟨_, l⟩ := aux_sym_10933.aux_exists_lem_184 e m
  aux_sym_6522.aux_sym_9612.aux_decl_49 (aux_sym_10933.aux_lem_7800 e m l).aux_sym_4369 (Ideal.mem_span_singleton_self (p : S)) (δ := δ.toLinearMap.toAddMonoidHom.comp x)
    (fun f g => (congrArg δ (map_mul x f g)).trans (δ.leibniz _ _)) a.dt f
variable (N k) in
def AuxNs307 (s : S →+* A) (β : B →+* A) : Prop := s.comp x = β.comp ι ∧ s.comp x' = β.comp ι' ∧
  (p : A) ^ k • Γ.map s = (p : A) ^ N • c.map β ∧ IsUnit (p : A) ∧ IsUnit (s Γ.det)
variable {ι ι' c x x' Γ}
theorem aux_sym_302 (T : aux_sym_3127 a a' 𝓗 B ι ι' ω ζ k c) (G : aux_sym_4504.aux_sym_6424.AuxStruct77 e.H e.μ a.R) (m : a ∈ e.𝒜 L) (m' : a' ∈ e.𝒜 L) (h : AuxNs4262 p S) (f : AuxNs6441 e.H e.μ Γ)
    (g : aux_sym_6424 a a' x x' Γ) (δ : aux_sym_10287 S) (i) (t : ∀ j, δ (x (a.t j)) = if i = j then 1 else 0) {s : S →+* A} {β}
    (o : AuxNs307 N k ι ι' c x x' Γ s β) : ∃ (j : ℕ) (d : aux_sym_10287 B), AuxNs307 N k ι ι' c x x' Γ (aux_decl_343 s (p ^ j) δ) (aux_decl_343 β 1 d) := by
  obtain ⟨j, d, d1, d2, d3⟩ := T.aux_sym_1508 i
  obtain ⟨aux_sym_9003, aux_sym_6212, aux_sym_2337, aux_sym_4882, aux_sym_2799⟩ := o
  have h1 := congrArg s.mapMatrix (g (.id _) (.id _) δ)
  have h2 := congrArg β.mapMatrix d3
  rw [← e.hH.2.1, aux_sym_6671.L.aux_sym_8511] at h2
  simp only [aux_sym_6649.aux_sym_78, t, map_add, map_mul, RingHom.mapMatrix_apply, aux_decl_282, aux_decl_78, ← aux_sym_6212] at h1 h2
  simp only [apply_ite s, map_one, map_zero, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true, aux_sym_9003] at h1
  rw [← aux_eq_lem_10227] at h2
  have aux_sym_1211 := a'.aux_sym_1211.map (s.comp x')
  rw [RingHom.map_det] at aux_sym_1211
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := aux_sym_110 (G.map (β.comp ι)) (Y := fun j r => s.comp x' (a'.A j r)) (fun j => (e.s.low j).1) (fun j => by
      have := e.hH.2.2 (e.s.low j).1
      rw [(e.s.low j).2] at this
      simp at this
      omega) aux_sym_1211 h1 h2 aux_sym_2337 (aux_decl_667 f s) (fun i j l => by simp [f i j l])
    (fun i j l => by simp [aux_decl_311.1 T.lie.1 i j l]) (by
      rw [det_smul]
      rw [RingHom.map_det] at aux_sym_2799
      exact ((aux_sym_4882.pow _).pow _).mul aux_sym_2799)
  have aux_sym_1323 := RingHom.congr_fun aux_sym_9003
  have aux_sym_1492 := RingHom.congr_fun aux_sym_6212
  have aux_sym_4257 := congrFun aux_sym_5336
  simp only [RingHom.comp_apply, Pi.smul_apply, smul_eq_mul] at aux_sym_1323 aux_sym_1492 aux_sym_4257
  refine ⟨j, d, RingHom.ext fun r => TrivSqZeroExt.ext ?_ ?_, RingHom.ext fun r => TrivSqZeroExt.ext ?_ ?_,
    Matrix.ext fun u v => TrivSqZeroExt.ext ?_ ?_, TrivSqZeroExt.isUnit_iff_isUnit_fst.2 aux_sym_4882,
    TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (by rwa [aux_eq_lem_2885])⟩
  · simp [aux_eq_lem_2885, aux_sym_1323]
  · simp [eq_of_derivation_ring_hom_lem_32, aux_decl_49 x m h δ r, t, d1, aux_sym_1323]
  · simp [aux_eq_lem_2885, aux_sym_1492]
  · simp only [RingHom.comp_apply, eq_of_derivation_ring_hom_lem_32, aux_decl_49 x' m' h δ r, d2 r, map_sum, map_mul, Finset.mul_sum, ← mul_assoc, aux_sym_1492, aux_sym_4257, one_mul, mul_comm]
  · simpa [aux_eq_lem_2885] using congrFun₂ aux_sym_2337 u v
  · simpa [aux_eq_lem_2885, eq_of_derivation_ring_hom_lem_32] using congrFun₂ aux_sym_5555 u v
open MvPowerSeries in
theorem aux_sym_2358 (aux_sym_7314 : auxDef_6781) : auxDef_13910 := fun D 𝒞 g _ => (aux_decl_173 g.hH.1).imp fun c h => ⟨h.1, by
  rintro p _ e rfl l M aux_sym_3979 a m a' m' N κ
  have := (e.fld_1150.phi _ a m).1
  have := a.aux_sym_7045
  have := aux_sym_94 a.aux_sym_6746
  have := (e.w.V.subtype.comp e.ι).charZero
  by_cases n : ∃ α₀, normDef_41 (3 * M) (aux_sym_4055 p α₀) κ
  swap
  · exact ⟨1, one_ne_zero, fun α _ _ _ _ _ _ _ t => (n ⟨α, t.2.1⟩).elim⟩
  obtain ⟨α₀, g⟩ := n
  obtain ⟨B, _, ι, ι', ω, ζ, k, c, T⟩ := e.fld_1150.tg M aux_sym_3979 a m a' m' (2 * N) False α₀
  obtain ⟨P, P0, hP⟩ := aux_decl_80 ι (Sum.elim (ι' ∘ a'.t) fun l : _ × _ => c l.1 l.2) (Sum.elim 1 fun _ => p ^ k) (Sum.elim 1 fun _ => p ^ (2 * N))
    (Sum.rec (fun _ => one_ne_zero) fun _ => (a.aux_sym_6746.pow k).ne_zero)
    (Sum.rec (fun l => (T.alg _ (.inl ⟨l, rfl⟩)).1) fun l => (T.alg _ (.inr ⟨l.1, l.2, rfl⟩)).1)
  refine ⟨P, P0, fun α y x x' Γ ht f fl ⟨t1, t2, E, E', o, o', t⟩ => ?_⟩
  obtain ⟨c', c1, c2⟩ := complex_eq_lem_486 (k := k) t
  obtain ⟨z, -, aux_sym_7014, aux_sym_619, rfl⟩ := (T.aux_sym_8060 _ _ c').2 ⟨α, (aux_sym_205 (aux_lem_24013 aux_sym_3979) g).2 ⟨t1, t2, False.elim⟩, y, E, E', o, o', c1⟩
  have b : AuxNs307 (2 * N) k ι ι' c x x' Γ (e.w.V.subtype.comp (e.ι.comp constantCoeff)) (e.w.V.subtype.comp z) :=
    ⟨congrArg e.w.V.subtype.comp aux_sym_7014.symm, congrArg e.w.V.subtype.comp aux_sym_619.symm, c2.symm, (Nat.cast_ne_zero.2 aux_decl_168.ne_zero).isUnit,
      by rw [RingHom.map_det]; exact aux_sym_9398 o' t1 t⟩
  have v := @aux_sym_7754 e.W _ (Fin e.s.m) _ _ (fun u => ∀ (A : Type) [CommRing A] (s : _ →+* A) β, AuxNs307 (2 * N) k ι ι' c x x' Γ s β → s u = 0)
    (fun u h => Subtype.ext (Subtype.ext (h ℂ _ _ b))) fun u i hu A _ s β o => by
    obtain ⟨j, d, o'⟩ := aux_sym_302 T ((h.2 p _ aux_decl_168 l (aux_sym_10933.aux_sym_6537 e.toAuxStruct242)).2 _ _ a.aux_sym_7045 (Ideal.mem_span_singleton_self _)) m m'
      (aux_sym_5200.aux_sym_287 (aux_sym_7314.2 p e.toLoc).2.1) f fl (derivationDef (pderiv i)) i (fun j => by
        obtain ⟨c, h⟩ := ht j
        show pderiv i _ = _
        simp [h, pderiv_X, Pi.single_apply, eq_comm]) o
    exact (o.2.2.2.1.pow j).mul_right_eq_zero.1 ((eq_of_derivation_ring_hom_lem_32 s _ (derivationDef (pderiv i)) u).symm.trans (congrArg TrivSqZeroExt.snd (hu _ _ _ o')))
  refine ⟨fun i => v fun A _ s β o => ?_, fun i j => v fun A _ s β o => ?_⟩ <;> rw [Polynomial.hom_eval₂, o.1]
  · exact hP (.inl i) A β _ (congrArg _ (RingHom.congr_fun o.2.1 _))
  · exact hP (.inr (i, j)) A β _ (by simpa using congrFun₂ o.2.2.1 i j)⟩

end aux_sym_6671.aux_sym_6390.aux_sym_1455
