import Proofs.MvPolynomial.MvpolyMatrixDet128
import Proofs.MvPolynomial.MvpolySubmoduleIdeal15

set_option autoImplicit false
namespace aux_sym_7646
open MvPolynomial aux_sym_4033 aux_sym_7657

theorem aux_sym_7657.aux_lem_289 (cr : AuxNs1834) {N n a c : ℕ} {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (e : ℕ) (γ : aux_decl_973 N n a A) (G : Fin c → aux_sym_123 N A)
    (κ : Fin c → Fin N) (μ : Fin (n + 1) → Fin N) (l l' : Fin N) (S S' : Fin a → Fin (n + 1) → Fin N) :
    map ψ (rel e γ G κ μ l l' S S') = rel e (fun l S => map ψ (γ l S)) (aux_sym_10091 ψ G) κ μ l l' S S' := by
  have h : ∀ s : Fin (n + 1) → Fin N, map ψ (Matrix.of fun i j => aux_decl_801 G κ (μ i) (X (s j))).det =
      (Matrix.of fun i j => aux_decl_801 (aux_sym_10091 ψ G) κ (μ i) (X (s j))).det := fun s => by
    rw [RingHom.map_det]
    refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
    exact ((cr N c A G κ (μ i)).2.2.2.2 B ψ (X (s j))).symm.trans (congrArg _ (map_X ψ (s j)))
  unfold rel
  rw [map_sub, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_X, map_X, map_prod, map_prod]
  simp only [h]

theorem aux_lem_18142 : idealRingHomEvalDef_2 → mvpolyRingHomEvalDef_6 → AuxNs1834 → ringHomEvalDef_4 → ringHomDef_46 := by
  intro aux_sym_6198 gb cr ci N n d a b E J _ _ G₀ ⟨hom, aux_sym_4101, e, γ₀, can⟩
  have on : ∀ (A J : Type) [CommRing A] [Fintype J] (G : J → aux_sym_123 N A) (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k),
      aux_sym_7508 (gen G) φ x ↔ x ≠ 0 ∧ ∀ j, eval₂ φ x (G j) = 0 := fun A J _ _ G k _ φ x => ((gb N A J G).1 k φ x).1
  have aux_sym_9136 : ∀ (J : Type) [Fintype J] (F : J → aux_sym_123 N E) f, mvpolyRingHomEvalDef_15 F f → ∀ l, ∃ e : ℕ, (X l * f) ^ e ∈ Ideal.span (Set.range F) :=
    fun J _ F f h => (aux_sym_6198 N E (gen F)).2.2.2.2.1 f fun k _ φ x o => h k φ x ((on E J F k φ x).1 o)
  suffices h : aux_sym_9184 E fun A _ ι => ∀ G : J → aux_sym_123 N A, aux_sym_10091 ι G = G₀ → ringHomEvalDef_3 (N - (n + 1)) G ∧ ∃ e γ, AuxNs3658 n a b e (gen G) γ by
    obtain ⟨T, f, h⟩ := h
    exact ⟨T, f, fun A _ ι G i s q => ⟨fun j => IsHomogeneous.of_map i ((congrFun q j).symm ▸ hom j : (aux_sym_10091 ι G j).IsHomogeneous d), h A ι i s G q⟩⟩
  by_cases le : n + 1 ≤ N
  swap
  · refine (aux_sym_7754 aux_sym_9136 (F₀ := G₀) (f₀ := 1) fun k _ φ x o => absurd ?_ le).mono fun A _ ι _ h G q => ?_
    · have o' := (on E J G₀ k φ x).2 o
      obtain ⟨w, c, aux_sym_3055, aux_sym_2416, -⟩ := can.2 k φ x o'.1 o'.2
      exact ((((gb N E J G₀).1 k φ x).2 o').2 n w ⟨aux_sym_3055, aux_sym_2416⟩).1
    · have z : ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), ¬ aux_sym_7508 (gen G) φ x := fun k _ φ x o =>
        one_ne_zero ((eval₂_one φ x).symm.trans (h G 1 (congrFun q) (map_one _) k φ x ((on A J G k φ x).1 o)))
      exact ⟨fun k _ φ x o => absurd o (z k φ x), 0, fun _ _ => 0, fun _ _ => isHomogeneous_zero _ _ _, fun k _ φ x x0 o => absurd ⟨x0, o⟩ (z k φ x)⟩
  have c := (ci N n a b e E J G₀ γ₀ aux_sym_4101 le can.1).1 can
  obtain ⟨m, t, ht⟩ := aux_sym_7657.fin (F := G₀) (H := fun s : {s : (Fin (N - (n + 1)) → J) × (Fin (N - (n + 1)) → Fin N) × aux_sym_123 N E //
      ∀ j, s.2.2 * G₀ j ∈ gen (G₀ ∘ s.1)} => s.1.2.2 * aux_sym_14 G₀ s.1.1 s.1.2.1) fun k _ φ x o => by
    obtain ⟨ι, κ, h, p, q⟩ := aux_sym_4101 k φ x ((on E J G₀ k φ x).2 o)
    exact ⟨⟨(ι, κ, h), p⟩, q⟩
  have a1 := aux_sym_7657.lift fun i => (t i).1.2.2
  have a2 := aux_sym_7657.lift (Function.uncurry γ₀)
  have a3 := nz aux_sym_9136 ht
  have aux_sym_6438 := aux_sym_9184.all fun i => aux_sym_9184.all fun j => aux_sym_10485 ((t i).2 j)
  have aux_sym_6135 := nz aux_sym_9136 (F₀ := G₀) (H₀ := Function.uncurry γ₀) fun k _ φ x o => by
    obtain ⟨l, S, q⟩ := (c k φ x ((on E J G₀ k φ x).2 o)).1
    exact ⟨(l, S), q⟩
  have aux_sym_1912 := aux_sym_9184.all fun ι : Fin (N - (n + 1)) → J => aux_sym_9184.all fun κ => aux_sym_9184.all fun μ => aux_sym_9184.all fun l => aux_sym_9184.all fun l' => aux_sym_9184.all fun S => aux_sym_9184.all fun S' =>
    aux_sym_7754 aux_sym_9136 (F₀ := G₀) (f₀ := rel e γ₀ (G₀ ∘ ι) κ μ l l' S S') fun k _ φ x o => (c k φ x ((on E J G₀ k φ x).2 o)).2 ι κ μ l l' S S'
  refine (a1.aux_decl_400 (a2.aux_decl_400 (a3.aux_decl_400 (aux_sym_6438.aux_decl_400 (aux_sym_6135.aux_decl_400 aux_sym_1912))))).mono ?_
  rintro A _ ι inj ⟨⟨h, aux_sym_8407⟩, ⟨γ, aux_sym_6691⟩, aux_sym_5404, aux_sym_9087, aux_sym_7089, aux_sym_4226⟩ G rfl
  obtain rfl : (fun l S => map ι (γ (l, S))) = γ₀ := funext fun l => funext fun S => aux_sym_6691 (l, S)
  have s : ringHomEvalDef_3 (N - (n + 1)) G := fun k _ φ x o => by
    obtain ⟨i, q⟩ := aux_sym_5404 G (fun i => h i * aux_sym_14 G (t i).1.1 (t i).1.2.1) (fun _ => rfl)
      (fun i => (map_mul _ _ _).trans (congrArg₂ (· * ·) (aux_sym_8407 i) (((gb N A J G).2.2.2 E ι).2.1 _ _ _).symm)) k φ x ((on A J G k φ x).1 o)
    exact ⟨_, _, h i, fun j => aux_sym_9087 i j (G ∘ (t i).1.1) _ (fun _ => rfl) ((map_mul _ _ _).trans (congrArg (· * map ι (G j)) (aux_sym_8407 i))), q⟩
  refine ⟨s, e, fun l S => γ (l, S), (ci N n a b e A J G _ s le fun l S => IsHomogeneous.of_map inj (can.1 l S)).2 fun k _ φ x o => ⟨?_,
    fun ι' κ μ l l' S S' => aux_sym_4226 ι' κ μ l l' S S' G _ (fun _ => rfl) (aux_sym_7657.aux_lem_289 cr ι e _ _ κ μ l l' S S') k φ x ((on A J G k φ x).1 o)⟩⟩
  obtain ⟨i, q⟩ := aux_sym_7089 G γ (fun _ => rfl) aux_sym_6691 k φ x ((on A J G k φ x).1 o)
  exact ⟨i.1, i.2, q⟩

end aux_sym_7646
