import Proofs.Matrix.MatrixIdealRingHomEqZero

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.AuxNs4163
open Matrix aux_sym_4504 aux_sym_4504.aux_sym_6424
open aux_sym_7836 (AuxNs4060)
open Lie (AuxNs120)
open aux_sym_5566 (G AuxStruct242 aux_sym_8465)
open Ideal (span)
open Ideal.Quotient (mk)
variable {n l p c k : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {Λ : aux_sym_5566.AuxStruct24 l} {A B : Type} [CommRing A] [CommRing B] {g g' g'' : aux_sym_5046 n A}
variable {φ : A →+* A} {u : aux_sym_5046 n A}

open Classical in
def aux_sym_90 (H : AuxNs4060 n l) (Λ : aux_sym_5566.AuxStruct24 l) (g : aux_sym_5046 n A) : aux_sym_5046 n A := of fun i j => if H.wt i - H.wt j ∈ Λ then 0 else g i j
theorem aux_sym_8342 : aux_sym_90 H Λ g = 0 ↔ g ∈ AuxStruct242 H A Λ := by
  classical exact Matrix.ext_iff.symm.trans (forall₂_congr fun _ _ => ite_eq_left_iff)
theorem eq_of_ring_hom_lem_210 (f : A →+* B) : aux_sym_90 H Λ (g.map f) = (aux_sym_90 H Λ g).map f := Matrix.ext fun _ _ => by simp [aux_sym_90, apply_ite f]
theorem aux_sym_9171 (f : A →+* B) (i : Fin n) : (Pi.single i 1 : aux_sym_3583 n B) = f ∘ Pi.single i 1 := funext fun j => by
  simp [Pi.single_apply]
def aux_sym_253 (H : AuxNs4060 n l) (Λ : aux_sym_5566.AuxStruct24 l) (A : Type) [CommRing A] (g : aux_sym_5046 n A) : Option (Option (Fin n)) → aux_sym_5046 n A
  | none => aux_sym_90 H Λ g
  | some none => gᵀ * aux_sym_9261 H.L A * g - aux_sym_9261 H.L A
  | some (some i) => g * ad H.L A (Pi.single i 1) - ad H.L A (g *ᵥ Pi.single i 1) * g
theorem eq_of_ring_hom_lem_90 (f : A →+* B) (s) : aux_sym_253 H Λ B (g.map f) s = (aux_sym_253 H Λ A g s).map f := by
  rcases s with _ | _ | i
  · exact eq_of_ring_hom_lem_210 f
  · rw [aux_sym_253, aux_sym_253, Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, aux_eq_lem_6327, transpose_map]
  · rw [aux_sym_253, aux_sym_253, Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, aux_sym_9171 f, aux_eq_lem_1058, aux_eq_lem_10227, aux_eq_lem_10227]
theorem aux_iff_lem_1592 (γ : aux_sym_8465 H A) : (∀ s, aux_sym_253 H Λ A g s = 0) ↔ auxDef_3608 H Λ g := by
  refine ⟨fun h => ⟨⟨(isUnit_iff_isUnit_det _).2 ?_, aux_sym_5566.aux_lem_1673 fun i => sub_eq_zero.1 (h (some (some i)))⟩,
    aux_iff_lem_1332.1 (aux_sym_8342.1 (h none))⟩, fun a s => ?_⟩
  · have := γ.aux_sym_9261
    rw [← sub_eq_zero.1 (h (some none)), det_mul] at this
    exact isUnit_of_mul_isUnit_right this
  rcases s with _ | _ | i
  exacts [aux_sym_8342.2 (aux_iff_lem_1332.2 a.2), sub_eq_zero.2 (L.aux_sym_10576.aux_sym_9261 a.1.2 (mul_nonsing_inv _ (det_lem_27 a))), sub_eq_zero.2 (a.1.2 _)]
def aux_sym_1682 (H : AuxNs4060 n l) (Λ : aux_sym_5566.AuxStruct24 l) (A : Type) [CommRing A] (g : aux_sym_5046 n A) : Option (Fin n) → aux_sym_5046 n A
  | none => aux_sym_90 H Λ g
  | some i => ad H.L A (g *ᵥ Pi.single i 1) - (g * ad H.L A (Pi.single i 1) - ad H.L A (Pi.single i 1) * g)
theorem eq_of_ring_hom_lem_170 (f : A →+* B) (s) : aux_sym_1682 H Λ B (g.map f) s = (aux_sym_1682 H Λ A g s).map f := by
  rcases s with _ | i
  · exact eq_of_ring_hom_lem_210 f
  · rw [aux_sym_1682, aux_sym_1682, Matrix.map_sub _ (map_sub f), Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, aux_sym_9171 f, aux_eq_lem_1058,
      aux_eq_lem_10227, aux_eq_lem_10227]
theorem aux_eq_lem_7803 (s) : aux_sym_1682 H Λ A (g + g') s = aux_sym_1682 H Λ A g s + aux_sym_1682 H Λ A g' s := by
  rcases s with _ | i
  · exact Matrix.ext fun a b => by simp [aux_sym_1682, aux_sym_90, ite_add_ite]
  · simp only [aux_sym_1682, add_mulVec, L.aux_sym_5935]; noncomm_ring
theorem aux_eq_lem_12148 (π : A) (s) : aux_sym_1682 H Λ A (π • g) s = π • aux_sym_1682 H Λ A g s := by
  rcases s with _ | i
  · exact Matrix.ext fun a b => by simp [aux_sym_1682, aux_sym_90]
  · simp only [aux_sym_1682, smul_mulVec, L.aux_sym_8511, smul_sub, smul_mul_assoc, mul_smul_comm]
theorem aux_iff_lem_1056 (γ : aux_sym_8465 H A) : (∀ s, aux_sym_1682 H Λ A g s = 0) ↔ ∃ y ∈ aux_sym_5566.submoduleDef_96 H A Λ, g = ad H.L A y := by
  refine ⟨fun h => ?_, fun ⟨y, a, e⟩ s => ?_⟩
  · obtain ⟨y, rfl⟩ := γ.toAuxStruct77.aux_decl_300 fun i => sub_eq_zero.1 (h (some i))
    exact ⟨y, fun _ => γ.toAuxStruct77.aux_decl_429 (aux_sym_8342.1 (h none)), rfl⟩
  subst e
  rcases s with _ | i
  exacts [aux_sym_8342.2 (aux_sym_5566.aux_sym_3170 a), sub_eq_zero.2 (L.aux_eq_lem_5927 _ _)]
theorem aux_decl_208 {π : A} (z : π * π = 0) : auxDef_3608 H Λ (1 + π • g) ↔ ∀ s, aux_sym_1682 H Λ A (π • g) s = 0 := by
  have t : ∀ i, ad H.L A ((1 + π • g) *ᵥ Pi.single i 1) * (1 + π • g) - (1 + π • g) * ad H.L A (Pi.single i 1) =
      aux_sym_1682 H Λ A (π • g) (some i) := fun i => by
    have : ad H.L A ((π • g) *ᵥ Pi.single i 1) * π • g = 0 := by rw [smul_mulVec, L.aux_sym_8511, smul_mul_smul_comm, z, zero_smul]
    rw [aux_sym_1682, add_mulVec, one_mulVec, L.aux_sym_5935, add_mul, mul_add (ad H.L A (_ *ᵥ _)), this]; noncomm_ring
  have o : (1 : aux_sym_5046 n A) ∈ AuxStruct242 H A Λ := aux_iff_lem_1332.2 aux_lem_28096.2
  refine ⟨fun a s => ?_, fun h => ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse (B := 1 - π • g) ?_),
    aux_sym_5566.aux_lem_1673 fun i => (sub_eq_zero.1 ((t i).trans (h _))).symm⟩, aux_iff_lem_1332.1 (add_mem o (aux_sym_8342.1 (h none)))⟩⟩
  · rcases s with _ | i
    exacts [aux_sym_8342.2 ((Submodule.add_mem_iff_right _ o).1 (aux_iff_lem_1332.2 a.2)), (t i).symm.trans (sub_eq_zero.2 (a.1.2 _).symm)]
  · rw [mul_sub, mul_one, add_mul, one_mul, smul_mul_smul_comm, z, zero_smul, add_zero, add_sub_cancel_right]
theorem aux_sym_6727 : aux_sym_4960 p 0 0 g = g := by simp [aux_sym_4960]
theorem aux_sym_8929 : aux_sym_4960 p k 1 g = 1 + (p : A) ^ k • g := by simp [aux_sym_4960]
theorem aux_iff_lem_1034 (P : AuxNs4262 p A) : auxDef_3608 H Λ ((aux_sym_4960 p (k + 1) 1 g).map (mk (span {(p : A) ^ (k + 1 + 1)}))) ↔
    ∀ s, aux_sym_1682 H Λ _ (g.map (mk (aux_sym_6695 p A))) s = 0 := by
  have e : ∀ j, (p : A ⧸ span {(p : A) ^ (k + 1 + 1)}) ^ j = mk _ ((p : A) ^ j) := fun j => by rw [map_pow, map_natCast]
  rw [eq_of_ring_hom_lem_263, aux_sym_8929, aux_decl_208 (by
    rw [← pow_add, e]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (pow_dvd_pow _ (by omega))))]
  refine forall_congr' fun s => ?_
  rw [aux_eq_lem_12148, eq_of_ring_hom_lem_170, eq_of_ring_hom_lem_170, e, ← Matrix.ext_iff, ← Matrix.ext_iff]
  exact forall₂_congr fun a b => Ideal.Quotient.eq_zero_iff_mem.trans ((aux_iff_lem_885 P.1).trans Ideal.Quotient.eq_zero_iff_mem.symm)
theorem aux_sym_9384 (ex : aux_sym_9697) (el : aux_sym_8539) (hp : p.Prime) (γ : aux_sym_8465 H A) (P : AuxNs4262 p A) (l : Lift p φ) (a : auxDef_3608 H Λ u) (o : aux_sym_7783 p (k + 1) u 1) :
    ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (ψ : B →+* B) (h : aux_sym_5046 n B), aux_sym_5109 p H Λ φ u (k + 1) (k + 1 + 1) i ψ h := by
  obtain ⟨w, rfl⟩ := aux_lem_3528.1 o
  rw [← aux_sym_8929] at a ⊢
  have x : ∀ {T : Type} [CommRing T] (y : A →+* T), (p : T) = 0 → ∀ s, aux_sym_1682 H Λ T (w.map y) s = 0 := fun y z s =>
    (eq_of_ring_hom_lem_170 (g := w.map (mk (aux_sym_6695 p A))) (Ideal.Quotient.lift _ y (aux_sym_874 z y)) s).trans (by
      rw [(aux_iff_lem_1034 P).1 (of_ring_hom_lem_48 a _), Matrix.map_zero _ (map_zero _)])
  refine rel (c := 1) ex el hp γ P l (aux_sym_1682 H Λ) (fun _ _ _ _ f _ => eq_of_ring_hom_lem_170 f) (w := w) (one_mul 1) (fun T _ y v z h s => ?_)
    (fun T _ y v => aux_lem_3528.2 ⟨(p : T) ^ k • (v * w.map y), ?_⟩) (fun T _ v _ => aux_iff_lem_1034) (fun T _ => by simpa using aux_lem_22314)
    fun F _ _ f z => ?_
  · rw [aux_eq_lem_13814, mul_one, aux_eq_lem_7803, h, x y z, add_zero]
  · rw [eq_of_ring_hom_lem_263]; simp only [aux_sym_8929, aux_eq_lem_13814, mul_one, one_mul, mul_add, add_mul, smul_mul_smul_comm]; module
  obtain ⟨y, s, e⟩ := (aux_iff_lem_1056 (γ.map f)).1 (x f z)
  choose t ht using fun i => aux_sym_7952 hp (y i)
  refine ⟨_, (aux_iff_lem_1056 (γ.map f)).2 ⟨t, fun i b => (ht i).2 (s i b), rfl⟩, ?_, by simpa [aux_sym_8929, z] using one_mem _⟩
  rw [aux_eq_lem_13814, mul_one, e]
  exact (congrArg (· + _) (aux_eq_lem_10227 (aux_sym_1707 hp z) t).symm).trans ((L.aux_sym_5935 _ _).symm.trans (congrArg _ (funext fun i => (ht i).1)))
def aux_sym_10258 (H : AuxNs4060 n l) (c : ℕ) : Prop := ∀ Λ (p : ℕ) (F : Type) [Field F] [IsAlgClosed F], p.Prime → (p : F) = 0 →
  IsUnit (c.factorial : F) → ∀ g ∈ G H Λ (⊤ : Subring F), ∃ h ∈ G H Λ (⊤ : Subring F), h * g = h.map (· ^ p)
theorem aux_lem_12047 (h : aux_sym_5566.auxDef_11238) (h' : aux_sym_5566.auxDef_4223) (σ : aux_sym_5566.Std H) : ∃ c, 0 < c ∧ aux_sym_3755 H c ∧ aux_sym_10258 H c := by
  obtain ⟨c, c0, κ⟩ := aux_sym_8905 h σ
  obtain ⟨c', -, a⟩ := h' n l H σ
  refine ⟨c + c', by omega, κ.mono (by omega), fun Λ p F _ _ hp z u g hg => ?_⟩
  have := local_ring_lem_7 F; have := local_ring_lem_11 F
  obtain ⟨h, b, e⟩ := a Λ F (aux_sym_1707 hp z) p 1 hp.two_le (aux_decl_7 (aux_lem_14268 (by omega) u)) (fun x => (sub_self (x ^ p)).symm ▸ zero_mem _)
    (aux_lem_28096 (Λ := ⊤)).1 (fun i j o => by rw [not_not.1 fun d => o (one_apply_ne d)]) g hg
  exact ⟨h, b, (mul_one _).symm.trans (e.trans (one_mul _))⟩
theorem ring_hom_exists_of_prime_lem (ex : aux_sym_9697) (el : aux_sym_8539) (hp : p.Prime) (hc : c < p) (κ : aux_sym_3755 H c) (aux_sym_4565 : aux_sym_10258 H c) (P : AuxNs4262 p A) (l : Lift p φ)
    (a : auxDef_3608 H (aux_sym_5566.aux_sym_1389 ⊤ μ) u) (o : ringHomSubringDef H u) (k : ℕ) :
    ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (ψ : B →+* B) (h : aux_sym_5046 n B), aux_sym_5109 p H (aux_sym_5566.aux_sym_1389 ⊤ μ) φ u 0 (k + 1) i ψ h := by
  have v := of_prime_lem_152 hp hc (aux_sym_211 P)
  have γ := (κ.aux_sym_9587 A v).1
  induction k with
  | zero =>
    refine rel (c := 0) ex el hp γ P l (aux_sym_253 H (aux_sym_5566.aux_sym_1389 ⊤ μ)) (fun _ _ _ _ f _ => eq_of_ring_hom_lem_90 f) (w := 0) (mul_nonsing_inv _ (det_lem_27 a))
      (fun T _ y x _ h => ?_) (fun T _ y x => ?_) (fun T _ x γ _ => ?_) (fun T _ => aux_lem_10675) fun F _ _ f z => ?_
    · rw [Matrix.map_zero _ (map_zero y), add_zero]
      exact (aux_iff_lem_1592 (γ.map y)).2 (aux_lem_31527 ((aux_iff_lem_1592 (γ.map y)).1 h) (of_ring_hom_lem_48 a y))
    · rw [Matrix.map_zero _ (map_zero y), add_zero, aux_sym_6727, aux_sym_6727]; exact aux_lem_22314
    · rw [aux_sym_6727, zero_add, pow_one, aux_iff_lem_1592 (γ.map (mk _))]
    have δ := κ.aux_sym_9587 F (of_ring_hom_lem_134 v f)
    obtain ⟨h, b, e⟩ := aux_sym_4565 _ p F hp z (of_ring_hom_lem_134 v f) _ (aux_lem_26682 δ.1.toAuxStruct77 (aux_sym_5807 δ.1 δ.2 (o.2 F f) (of_ring_hom_lem_48 a f)))
    exact ⟨h, (aux_iff_lem_1592 δ.1).2 (aux_lem_5729 δ.1.toAuxStruct77 b), by
      rw [Matrix.map_zero _ (map_zero f), add_zero, ← e, nonsing_inv_mul_cancel_right _ _ (det_lem_27 (of_ring_hom_lem_48 a f))],
      by rw [aux_sym_6727]; exact aux_sym_5566.aux_lem_12449 le_top b⟩
  | succ k ih =>
    obtain ⟨B, _, i, ψ, h, b⟩ := ih
    have e := nonsing_inv_mul_cancel_right h (h.map ψ * u.map i) (det_lem_27 b.aut)
    obtain ⟨B', _, i', ψ', h', b'⟩ := aux_sym_9384 ex el hp (γ.map i) b.pad b.aux_sym_4565 (aux_lem_31527 (aux_lem_31527 (of_ring_hom_lem_48 b.aut ψ) (of_ring_hom_lem_48 a i)) (aux_lem_28887 b.aut))
      (of_det_lem_5 (det_lem_27 b.aut) (by rw [e, one_mul]; exact b.eq))
    exact ⟨B', _, _, _, _, b.comp el hp b' e⟩

theorem aux_sym_8816 (h : aux_sym_5566.auxDef_11238) (h' : aux_sym_5566.auxDef_4223) (ex : aux_sym_9697) (el : aux_sym_8539) : auxDef_12068 := fun _ _ _ σ => let ⟨c, c0, κ, aux_sym_4565⟩ := aux_lem_12047 h h' σ
  ⟨c, c0, fun _ p _ hp hc _ A _ φ u k P l a o => by
    rcases k with _ | k
    · exact ⟨A, _, .id A, φ, 1, P, ring_hom_lem_20, .id A, fun Q q _ => ⟨Q, q, Q.comap_id⟩, l, rfl, aux_lem_28096, aux_lem_10675,
        fun _ _ _ y _ _ _ _ _ _ => ⟨y, ⟨rfl, aux_lem_10675⟩, fun _ z => z.1⟩⟩
    obtain ⟨B, _, i, ψ, h, b⟩ := ring_hom_exists_of_prime_lem ex el hp hc κ aux_sym_4565 P l a o k
    refine ⟨B, _, i, ψ, h, b.pad, b.aux_sym_4369, b.fin, fun Q q m => ?_, b.aux_sym_4565, b.aux_sym_1126, b.aut, b.eq,
      fun T _ χ y ε P l c a => b.un T χ y ε P l c a aux_lem_10675⟩
    obtain ⟨F, _, _, f, rfl⟩ := aux_sym_9066 Q q
    obtain ⟨f, rfl, -⟩ := b.aux_sym_625 F f ((map_natCast f p).symm.trans m)
    exact ⟨_, RingHom.ker_isPrime f, rfl⟩⟩

end aux_sym_6671.aux_sym_6390.AuxNs4163
