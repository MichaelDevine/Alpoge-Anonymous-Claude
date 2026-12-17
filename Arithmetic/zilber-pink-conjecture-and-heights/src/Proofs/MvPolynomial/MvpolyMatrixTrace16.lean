import Proofs.Derivation.DerivationMvpolyPoly70

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace aux_sym_4729.C.AuxNs5435
open Matrix MvPolynomial aux_sym_6671 aux_sym_6671.aux_sym_7961 aux_sym_6671.aux_sym_7961.P aux_sym_4729.K aux_sym_4729.AuxNs924
open aux_sym_4702 (aux_sym_6157 aux_sym_4014 AuxNs895)
open M (aux_sym_6799 aux_sym_67 aux_sym_7035 aux_sym_5458 complexDef_498)
theorem aux_lem_26579 {s : Sc} {j k : ℕ} {α β γ : Type} [AuxNs165 ℂ α] [AuxNs165 ℂ β] [AuxNs165 ℂ γ] {a : α} {u : β} (r1 : complexDef_498 s.F) (f : β → γ)
    [h : aux_sym_3623 ℂ s (fun p : (α × β) × ℂ => f p.1.2) j] (hu : aux_sym_9152 ℂ (s.aux_sym_326 k) a u) (l : j + 2 ≤ k := by omega) : aux_sym_9152 ℂ (s.aux_sym_326 (k + 1)) a (f u) := fun x =>
  aux_decl_224 r1 (fun u t => t - AuxNs165.e (K := ℂ) (f u) x) (h := aux_sym_360.aux_sym_60 (i := j) (j := j) (h := aux_sym_360.snd (h := aux_sym_360.id' (h := ⟨h.p.c⟩))) (h' := ⟨h.p.c, K.P.co h.p.h x⟩))
    hu (sub_self _) ⟨AuxNs165.e (K := ℂ) (f u) x + 1, by simp⟩ (by omega) ()
theorem aux_sym_2646 {A : Type} [CommRing A] {N n : ℕ} {P : aux_sym_6279 A N n} (ok : P.AuxNs149) (i : Fin n) (r : aux_sym_3583 N A) :
    (of fun j => (P.d i ∘ r + r ᵥ* P.Γ i) ᵥ* P.c j) = (of fun j => r ᵥ* P.c j).map (P.d i) + (of fun j => r ᵥ* P.c j) * P.Γ i +
      (P.Γ i)ᵀ * of fun j => r ᵥ* P.c j := Matrix.ext fun j => congrFun <| by
  have a : P.d i ∘ (r ᵥ* P.c j) = (P.d i ∘ r) ᵥ* P.c j + r ᵥ* (P.c j).map (P.d i) := funext fun k => by
    simp [vecMul, dotProduct, Finset.sum_add_distrib, mul_comm, add_comm]
  have b : (P.Γ i)ᵀ j ᵥ* (of fun j => r ᵥ* P.c j) = r ᵥ* aux_decl_296 P.c ((P.Γ i)ᵀ j) := funext fun k => by
    simp only [vecMul, dotProduct, aux_decl_296, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, of_apply, Finset.mul_sum, mul_left_comm (r _)]
    exact Finset.sum_comm
  change (_ + _) ᵥ* P.c j = P.d i ∘ (r ᵥ* P.c j) + (r ᵥ* P.c j) ᵥ* P.Γ i + (P.Γ i)ᵀ j ᵥ* of fun j => r ᵥ* P.c j
  rw [a, b, add_vecMul, vecMul_vecMul, vecMul_vecMul, eq_add_of_sub_eq (ok.aux_sym_1508 i j), vecMul_add, vecMul_add]
  abel
theorem list_le_lem_6 {n : ℕ} : ∀ w : List (Fin n), w.length ≤ 3 → ∃ u, ∀ b, aux_sym_197 (u, b) = w := fun
  | [], _ => ⟨![none, none, none], fun _ => rfl⟩
  | [i], _ => ⟨![some i, none, none], fun _ => rfl⟩
  | [i, j], _ => ⟨![some i, some j, none], fun _ => rfl⟩
  | [i, j, k], _ => ⟨![some i, some j, some k], fun _ => rfl⟩
variable {F : ℕ → ℕ} {T : aux_sym_6157} {m : T.aux_sym_6412} {R n N : ℕ} {ξ : T.X} {ε : T.F →+* ℂ}
theorem complex_lem_24 (m0 : aux_sym_67 m R) {f} (h : aux_sym_5458 m R f) (x) : aux_sym_9152 ℂ (A 1 R) (aux_sym_6799 m x) (T.ev x f) := by
  classical
  obtain ⟨P, p, rfl⟩ := h
  exact aux_lem_21178 m0.1 m0.2.1 (P := map (algebraMap aux_sym_4014 ℂ) P) (Q := C ((1 : ℤ) : ℂ)) ⟨(Finset.sup_mono (support_map_subset _ _)).trans p.1, fun α => by
    rw [coeff_map]; exact K.P.aux_sym_2284 _ (p.2 α)⟩ (mvpoly_lem_295 (aux_lem_17504 (Int.ofNat_le.2 (K.P.aux_sym_105 m0.1 (k := 1))) (K.P.aux_sym_105 m0.1))) (by simp)
      (by rw [eval_C, Int.cast_one, mul_one, eval_map, comp_aeval_apply]; rfl)

theorem aux_decl_195 (g : AuxStruct114 F) (r1 : complexDef_498 F) (en : M.complexDef_352 F) (aux_sym_3555 : auxDef_2796 F) (aux_sym_4428 : complexDef_564 F) (kl : auxDef_12215) {D : AuxStruct54} {o : AuxNs895 T D} {K : aux_sym_2962.AuxStruct76 D} {μ : aux_sym_601 K} {ψ}
    {a₀ a : AuxStruct245 m n} {c₀ c : aux_sym_7961.AuxNs165 μ n} {L : Subring T.F} {P : aux_sym_6279 L N n} {𝓔 e e' f} {v v' : List (Fin n)}
    {w : Fin N → List (Fin n)} {b : Fin N → Fin n} (ms : aux_sym_7035 m R) (aux_sym_3262 : aux_decl_878 μ o m ψ) (gp : aux_sym_11009 ξ ε)
    (h₀ : ∀ b, ψ (a₀.t b) = c₀.t b ∧ ∀ f, ψ (a₀.d b f) = c₀.δ b (ψ f)) (h : ∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f))
    (i₀ : a₀.AuxStruct101 ξ) (ia : a.AuxStruct101 ξ) (hN : N ≤ R) (ok : P.AuxNs149) (hs : a₀.AuxNs346 P) (re : Real c₀ P (ψ.comp L.subtype) 𝓔)
    (hw : ∀ i, List.length (w i) ≤ 2 ∧ P.aux_sym_3864 (w i) (b i) = Pi.single i 1) (rj : aux_sym_9152 ℂ R (aux_sym_6799 m ξ) (of fun (u : aux_sym_7815 n) k => ε (P.aux_sym_3864 (aux_sym_197 u) u.2 k)))
    (l : v.length ≤ 3) (l' : v'.length ≤ 3) (hf : ψ f = aux_decl_156 c v e v' e') (aux_sym_7136 : aux_sym_9773 R m a (fun _ => True) f) :
    aux_sym_9773 (F^[50] R) m a (aux_sym_5458 m (F^[50] R)) f := by
  obtain ⟨s, rfl, aux_sym_10836, a2, a1, h_step_5113⟩ : ∃ s : Sc, s.F = F ∧ (∀ k, R ≤ s.aux_sym_326 k) ∧ (∀ x, A 2 x ≤ s.F x) ∧ A 1 R ≤ s.aux_sym_326 1 ∧ s.aux_sym_326 50 = F^[50] R :=
    ⟨aux_sym_6872 g ms.1.1, rfl, fun _ => (aux_sym_6872 g ms.1.1).up (i := 0), aux_sym_4136 g (n := 1) (by omega), aux_sym_4136 g (n := 1) (by omega) R, rfl⟩
  obtain ⟨d, d1, Φ, d2, -, d3, aux_sym_5663⟩ := aux_sym_7136
  obtain ⟨p, hp⟩ := list_le_lem_6 v l
  obtain ⟨p', hp'⟩ := list_le_lem_6 v' l'
  obtain ⟨η, he, hε⟩ := ring_hom_complex_eq_lem_9 gp
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := kl D K μ n c₀ N L P _ 𝓔 re
  have := aux_sym_2733.mk (ms.1.2.1.trans (aux_sym_10836 0))
  have := aux_sym_2733.mk (a.hn.trans_le (ms.1.2.2.2.1.trans (aux_sym_10836 0)))
  have := aux_sym_2733.mk (hN.trans (aux_sym_10836 0))
  have := aux_sym_2733.mk (d1.trans (aux_sym_10836 0))
  have en := fun k => en T m _ (aux_lem_8788 ms.1 (aux_sym_10836 k))
  let φ := ε.comp L.subtype
  have aux_sym_8307 : ∀ w b, w.length ≤ 3 → ∀ k, aux_sym_9152 ℂ (s.aux_sym_326 k) (aux_sym_6799 m ξ) fun i => φ (P.aux_sym_3864 w b i) := fun w b q k => by
    obtain ⟨u, q⟩ := list_le_lem_6 w q
    rw [← q b]; exact complex_lem_202 (fun j => rj ((u, b), j)) (aux_sym_10836 k)
  have h_step_32792 : ∀ i k, aux_sym_9152 ℂ (s.aux_sym_326 k) (aux_sym_6799 m ξ) ((P.Γ i).map φ) := fun i k => complex_lem_97 fun r => by
    have := aux_sym_8307 (i :: w r) (b r) (Nat.succ_le_succ (hw r).1) k
    rwa [show P.aux_sym_3864 (i :: w r) (b r) = P.Γ i r from Eq.trans (congrArg (fun x => P.d i ∘ x + x ᵥ* P.Γ i) (hw r).2) (funext fun j => by
      simp [Pi.single_apply, apply_ite (P.d i)])] at this
  have aux_sym_7125 : ∀ k i (x : L), aux_sym_9152 ℂ (s.aux_sym_326 k) (aux_sym_6799 m ξ) (ε x) → aux_sym_9152 ℂ (s.aux_sym_326 (k + 1)) (aux_sym_6799 m ξ) (ε (P.d i x)) := fun k i x q => by
    rw [(hs i).2, s.aux_decl_289]; exact aux_sym_3555 T m _ (aux_lem_8788 ms.1 (aux_sym_10836 k)) ξ ε gp n a₀ i x i₀ q
  have tt : ∀ w b, aux_sym_9152 ℂ (s.aux_sym_326 (2 * List.length w + 26)) (aux_sym_6799 m ξ) ((of fun j => P.aux_sym_3864 w b ᵥ* P.c j).map φ) := fun w b => by
    induction w with
    | nil =>
      convert aux_lem_26579 r1 (fun (q : (Fin n → Fin N → ℂ) × (Fin n → Fin N → ℂ)) => of fun j k => ∑ i, (q.1 i k * q.2 i j - q.1 i j * q.2 i k))
        (complex_lem_215 (complex_lem_97 fun i => aux_sym_8307 [] i (by simp) 25) (complex_lem_97 fun i => aux_sym_8307 [i] b (by simp) 25)) using 1
      exact Matrix.ext fun j k => (congrArg φ ((ψ.injective.comp Subtype.val_injective) (aux_sym_5555 b j k))).trans (by
        simp only [map_sum, map_sub, map_mul]; rfl)
    | cons i w ih =>
      rw [show P.aux_sym_3864 (i :: w) b = P.d i ∘ P.aux_sym_3864 w b + P.aux_sym_3864 w b ᵥ* P.Γ i from rfl, aux_sym_2646 ok]
      generalize (of fun j => P.aux_sym_3864 w b ᵥ* P.c j) = t at ih ⊢
      have u : aux_sym_9152 ℂ (s.aux_sym_326 (2 * w.length + 26 + 1)) (aux_sym_6799 m ξ) ((t.map (P.d i)).map φ) := fun p => aux_sym_7125 _ i (t p.1 p.2.1) (fun _ => ih p) ()
      rw [Matrix.map_add _ (map_add φ), Matrix.map_add _ (map_add φ), Matrix.map_mul, Matrix.map_mul, transpose_map]
      have := aux_lem_26579 r1 (fun q : aux_sym_5046 N ℂ × aux_sym_5046 N ℂ × aux_sym_5046 N ℂ => q.1 + q.2.1 * q.2.2 + q.2.2ᵀ * q.2.1) (complex_lem_215 u (complex_lem_215 (complex_lem_202 ih s.up) (h_step_32792 i _)))
      dsimp only at this
      exact complex_lem_202 this (s.up (by rw [List.length_cons]; omega))
  have aux_sym_6077 : aux_sym_9152 ℂ (s.aux_sym_326 30) (aux_sym_6799 m ξ) fun j => (P.c j).map φ := complex_lem_97 fun j => complex_lem_97 fun i => by
    have := complex_lem_202 (tt (w i) (b i)) (s.up (j := 30) (by have := (hw i).1; omega))
    simp only [(hw i).2, single_one_vecMul] at this
    exact fun k => this (j, k)
  obtain ⟨Y, aux_sym_2778, y2⟩ : ∃ Y : aux_sym_5046 N T.F, (of fun i j => ((P.c i * P.c j).trace : T.F)) * Y = 1 ∧ 𝓔 * (aux_sym_9261 D.L μ.M)⁻¹ * 𝓔ᵀ = Y.map ψ := by
    have u := mul_nonsing_inv (of fun i j => ((P.c i * P.c j).trace : T.F)) (Ne.isUnit fun z => (isUnit_det_of_left_inverse aux_sym_5336).ne_zero
      (((congrArg ψ z).symm.trans (ψ.map_det _)).symm.trans (map_zero ψ)))
    exact ⟨_, u, left_inv_eq_right_inv aux_sym_5336 ((map_mul ψ.mapMatrix _ _).symm.trans ((congrArg _ u).trans (map_one _)))⟩
  have aux_sym_4655 : aux_sym_9152 ℂ (s.aux_sym_326 33) (aux_sym_6799 m ξ) (Y.map ε) := complex_lem_97 fun i => complex_lem_97 fun j => aux_lem_7421 r1 a2 (k := 31) (fun i j => by
    convert aux_lem_26579 r1 (fun q : Fin N → aux_sym_5046 N ℂ => (q i * q j).trace) aux_sym_6077 using 1
    exact (AddMonoidHom.map_trace φ _).trans (congrArg _ Matrix.map_mul)) ((map_mul ε.mapMatrix _ _).symm.trans ((congrArg _ aux_sym_2778).trans (map_one _))) i j
  have aux_sym_1323 : AuxNs6498.aux_decl_38 (o.mat 1) = 1 := (congrArg _ (map_one _)).trans (map_one (Rat.castHom ℂ).mapMatrix)
  obtain ⟨κ, t1, -, t2⟩ := aux_sym_4428 T m _ (aux_lem_8788 ms.1 (aux_sym_10836 10)) ξ ε gp D o K μ ψ n a₀ a c₀ c 1 .refl aux_sym_3262
    (fun b => ⟨(h₀ b).1, (h b).1, fun f => ⟨(h₀ b).2 f, (h b).2 f⟩⟩) (fun x => ⟨fun y => by rw [aux_sym_1323, one_mulVec]; rfl, fun y _ => by
      rw [map_one, aux_sym_6671.L.aux_eq_lem_4667, one_mulVec]; exact ⟨Iff.rfl, fun _ => rfl⟩⟩)
    (fun j => by rw [inv_one, map_one]; exact s.aux_decl_289 9 ▸ (en 9 _).1 ξ gp.1 (complex_lem_383 j)) i₀ ia
  obtain ⟨X, hX⟩ : ∃ X, X = of κ * of fun (u : aux_sym_7815 n) k => (P.aux_sym_3864 (aux_sym_197 u) u.2 k : T.F) := ⟨_, rfl⟩
  have aux_sym_9222 : ∀ u, c.row (aux_sym_197 u) u.2 = (X.map ψ * 𝓔) u := fun u => by
    have := t2 u
    rw [aux_sym_1323, Matrix.map_one _ (map_zero _) (map_one _), vecMul_one] at this
    rw [hX, Matrix.map_mul, Matrix.mul_assoc]
    exact this.trans (funext fun k => (Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun u _ => congrArg _ (congrFun (eq_of_ring_hom_list_lem_2 re _ _) k).symm))
  have aux_sym_8421 : f = (X * Y * Xᵀ) (p, e) (p', e') := ψ.injective (by
    rw [hf, aux_decl_156, ← hp e, ← hp' e', aux_sym_9222 (p, e), aux_sym_9222 (p', e'), dotProduct_mulVec]
    refine congrFun₂ (show X.map ψ * 𝓔 * (aux_sym_9261 D.L μ.M)⁻¹ * (X.map ψ * 𝓔)ᵀ = (X * Y * Xᵀ).map ψ from ?_) (p, e) (p', e')
    simp only [Matrix.map_mul, transpose_map, ← y2, transpose_mul, Matrix.mul_assoc])
  have aux_sym_9739 : aux_sym_9152 ℂ (s.aux_sym_326 34) (aux_sym_6799 m ξ) (ε f) := by
    convert aux_lem_26579 r1 (fun q : Matrix (aux_sym_7815 n) (aux_sym_7815 n) ℂ × Matrix (aux_sym_7815 n) (Fin N) ℂ × aux_sym_5046 N ℂ => (q.1 * q.2.1 * q.2.2 * (q.1 * q.2.1)ᵀ) (p, e) (p', e'))
      (complex_lem_215 (u := (of κ).map ε) (complex_lem_202 t1 ((s.aux_decl_289 10).ge.trans s.up)) (complex_lem_215 (complex_lem_202 rj (aux_sym_10836 33)) aux_sym_4655)) using 1
    refine (congrArg ε aux_sym_8421).trans (congrFun₂ (show (X * Y * Xᵀ).map ε = _ from ?_) _ _)
    simp only [hX, Matrix.map_mul, transpose_map]; rfl
  have aux_sym_7625 : aux_sym_9152 ℂ (s.aux_sym_326 35) (aux_sym_6799 m ξ) (T.ev ξ Φ) := by
    rw [← he, ← aux_sym_5663, map_mul η, map_pow η, he, hε, map_mul (T.ev ξ)]
    have := aux_lem_26579 r1 (fun q : ℂ × ℂ × ℂ => q.1 * (q.2.1 * q.2.2) ^ d) (complex_lem_215 aux_sym_9739 (complex_lem_215 (complex_lem_383 (z := aux_sym_6799 m ξ) (a.I 0))
      (complex_lem_202 (complex_lem_24 ms.1 (ms.2 a.I) ξ) (a1.trans s.up))))
    exact this
  have := aux_sym_2733.mk (ms.1.2.2.2.1.trans (aux_sym_10836 0))
  have := aux_sym_2733.mk (ms.1.2.2.2.2.1.trans (aux_sym_10836 0))
  exact ⟨d, d1.trans ((aux_sym_10836 50).trans_eq h_step_5113), Φ, d2, (((en 36 Φ).2 (s.aux_decl_289 35 ▸ (en 35 Φ).1 ξ gp.1 aux_sym_7625)).2.2.1 _ (aux_sym_5 s _ _) d3 d2).imp fun _ q =>
    ⟨aux_sym_2248 q.1 ((s.aux_decl_289 36).ge.trans (s.up.trans_eq h_step_5113)), q.2⟩, d3, aux_sym_5663⟩

end aux_sym_4729.C.AuxNs5435
